"""Pack sparse polynomial coefficient/delta pairs, with bounded termwise backreferences."""
from argparse import ArgumentParser
from collections import Counter, defaultdict, deque
from pathlib import Path
import re

from IsoclinicGlobal import require


def zigzag(v):
    return 2*abs(v)-int(v<0)

def unzigzag(v):
    return -(v//2+1) if v%2 else v//2

def varint(v):
    require(0<=v<128**64, "The variable-length integer exceeds the Lean decoder bound")
    out=bytearray()
    while v>=128:
        out.append(128+(v%128))
        v//=128
    out.append(v)
    return out

def addresses(terms):
    size=len(terms[0][0])
    degree=tuple(max(1+e[i] for e,_ in terms) for i in range(size))
    prev=0
    pairs=[]
    for e,c in terms:
        pos=0
        for radix, digit in zip(degree,e):
            pos=pos*radix+digit
        pairs.append((pos-prev,c))
        prev=pos
    return degree,pairs

def encode(terms,dictionary):
    dims,pairs=addresses(terms)
    codes={v:i for i,v in enumerate(dictionary)}
    candidates=defaultdict(lambda:deque(maxlen=96))
    out=bytearray()
    i=0
    while i<len(pairs):
        best=0
        distance=0
        if i+2<len(pairs):
            signature=tuple(pairs[i:i+3])
            for a in reversed(candidates[signature]):
                n=3
                while n<130 and i+n<len(pairs) and pairs[i+n]==pairs[a+n]:
                    n+=1
                if n>best:
                    best,distance=n,i-a
        if best>=3 and 1+len(varint(distance))<best:
            out.append(128+best-3)
            out.extend(varint(distance))
            end=i+best
        else:
            out.append(codes.get(pairs[i],127))
            if out[-1]==127:
                for v in pairs[i]:
                    out.extend(varint(zigzag(v)))
            end=i+1
        while i<end:
            if i+2<len(pairs):
                candidates[tuple(pairs[i:i+3])].append(i)
            i+=1
    return dims,bytes(out)

def decode(dims, data, dictionary):
    pos=0
    pairs=[]
    def var():
        nonlocal pos
        v=shift=0
        while True:
            digit=data[pos]
            pos+=1
            v|=(digit%128)<<shift
            if digit<128:
                return v
            shift+=7
    while pos<len(data):
        code=data[pos]
        pos+=1
        if code<127:
            pairs.append(dictionary[code])
        elif code==127:
            pairs.append((unzigzag(var()),unzigzag(var())))
        else:
            distance=var()
            require(0<distance<=len(pairs), "Invalid polynomial backreference")
            for _ in range(code-128+3):
                pairs.append(pairs[-distance])
    terms=[]
    idx=0
    for delta,c in pairs:
        idx+=delta
        require(idx>=0, "Negative monomial address")
        digits=[]
        carry=idx
        for b in reversed(dims):
            carry,digit=divmod(carry,b)
            digits.append(digit)
        require(carry==0, "Monomial does not fit its degree box")
        terms.append((tuple(reversed(digits)),c))
    return terms

TERM = r"⟨\s*(-?\d+),\s*!\[([\d,\s]+)\]\s*⟩"
TABLE = re.compile(r"\[\s*"+TERM+r"(?:\s*,\s*"+TERM+r")*\s*\]")
TAGGED_TERM = r"(?:⟨\s*|\(\s*)"+TERM+r"\s*,\s*(\d+)\s*(?:⟩|\))"
TAGGED_TABLE = re.compile(r"\[\s*"+TAGGED_TERM+r"(?:\s*,\s*"+TAGGED_TERM+r")*\s*\]")
HERE = Path(__file__).resolve().parent


def terms_of(raw):
    return tuple((tuple(map(int,e.split(","))), int(c)) for c,e in re.findall(TERM,raw))


def literal_tables(paths):
    unique = set()
    source_bytes = 0
    for path in paths:
        for match in TABLE.finditer(path.read_text(encoding="utf8")):
            unique.add(terms_of(match[0]))
            source_bytes += len(match[0].encode())
    return sorted(unique), source_bytes


def codebook(tables):
    counts = Counter(pair for terms in tables for pair in addresses(terms)[1])
    return sorted(counts,key=lambda p:(-counts[p],p))[:127]


def verify(tables, dictionary):
    total = 0
    for terms in tables:
        dims,data=encode(terms,dictionary)
        require(decode(dims,data,dictionary)==list(terms),"Sparse table failed to round-trip")
        total+=len(data)
    return total


def named_table(module, name):
    text=(HERE/(module+".lean")).read_text(encoding="utf8")
    head=re.search(r"\bdef "+name+r" : List \(Term \d+\) := ",text)
    require(head is not None, f"Missing declaration {name}")
    match=TABLE.match(text,head.end())
    require(match is not None, f"No literal table in {name}")
    return terms_of(match[0])


def sample(target):
    tests=[("face","SixChamberFaces.divisor179",named_table("SixChamberFaces","divisor179")),
           ("tail","SharedTailTables.table .middle 0 2",named_table("SharedTailTables","mid02"))]
    source=(HERE/"SixTwoSingletonData.lean").read_text(encoding="utf8").split("private def certificate6 :",1)[1]
    weights=TAGGED_TABLE.match(source.split("weighted :=",1)[1].lstrip())
    require(weights is not None,"Missing weighted cone certificate")
    tagged=tuple((tuple(map(int,e.split(',')))+(int(j),),int(c)) for c,e,j in re.findall(TAGGED_TERM,weights[0]))
    require(all(len(e)==6 and 0<=e[-1]<24 for e,_ in tagged),"Invalid generator index")
    tables=[t for _,_,t in tests]+[tagged]
    dictionary=codebook(tables)
    verify(tables,dictionary)
    lines=["import MDO4.SparseTermEncoding","import MDO4.SixChamberFaces","import MDO4.SharedTailTables",
           "import MDO4.SixTwoSingletonData","",
           "/-! End-to-end kernel comparisons for sparse terms and their finite generator indices. -/",
           "namespace OMA.MDO4.SparseTermEncodingCheck","","open SparseTermEncoding (decode same eq_of_same)","",
           "private def dictionary : Array (ℤ × ℤ) := #["+
           ", ".join("("+str(a)+", "+str(b)+")" for a,b in dictionary)+"]",""]
    for label,original,terms in tests:
        dims,data=encode(terms,dictionary)
        encoded="0x"+format(int.from_bytes(data,"little"),"x")
        bases="!["+", ".join(map(str,dims))+"]"
        lines += ["set_option maxRecDepth 32000 in","set_option maxHeartbeats 0 in",
                  f"theorem {label} : decode dictionary {bases} {len(terms)} {encoded} = {original} :=",
                  "  eq_of_same _ _ (by decide +kernel)",""]
    dims,payload=encode(tagged,dictionary)
    bases="!["+",".join(map(str,dims))+"]"
    encoded=hex(int.from_bytes(payload,'little'))
    table=f"decode dictionary {bases} {len(tagged)} {encoded}"
    lines += ["set_option maxRecDepth 64000 in", "set_option maxHeartbeats 0 in",
              f"theorem generator_weights : SparseTermEncoding.tagged ({table}) = (SixTwoSingletonData.certificate 5).weighted := by",
              "  rw [← SparseTermEncoding.tagged_attach ((SixTwoSingletonData.certificate 5).weighted)]",
              "  exact congrArg SparseTermEncoding.tagged (eq_of_same _ _ (by decide +kernel))", "",
              "end OMA.MDO4.SparseTermEncodingCheck",""]
    target.write_text("\n".join(lines),encoding="utf8",newline="\n")


if __name__=="__main__":
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("inputs",nargs="*",type=Path,help="Lean files containing literal polynomial tables")
    parser.add_argument("--sample",type=Path,help="write the three end-to-end Lean checks")
    args=parser.parse_args()
    if args.inputs:
        tables,size=literal_tables(args.inputs)
        dictionary=codebook(tables)
        count=verify(tables,dictionary)
        print(f"Checked {len(tables)} distinct tables, {size} literal source bytes, {count} packed data bytes.")
    if args.sample:
        sample(args.sample)
