"""Reconstruct row 75 using the common guard library on both original orders."""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from math import lcm
from pathlib import Path
from HoldenChambers import exponents
from RecursiveSectionPrograms import donor_reference, ordered, vector
from RecursiveSectionSigns import ARCHIVE_KINDS, archive_programs, decode_support, verify_archive
from RecursiveCatalogPrograms import Catalog, CONDITIONAL, CROSSED, ROWS

KINDS = {'DCF':1,'DFF':2,'CCF':3,'CFF':4}


def table(p):
    out = []
    for powers,c in sorted(p.items()):
        word = 0
        for n in powers:
            if n >= 10:
                raise ValueError('A chamber exponent needs a larger radix')
            word = 10*word+n
        out.append(f'({c},{word})')
    return '(orderTable ['+','.join(out)+'])'


def render():
    catalog = Catalog(ROWS + CONDITIONAL + CROSSED)
    p = catalog.program
    axes = p.by_id[75]
    _,native = p.rows[axes]
    archived = next(item for item in archive_programs(p.factors) if decode_support(item[0])==axes)
    verify_archive(archived,p.sections,p.factors,{face for face in p.sections if len(face)<6})
    _, _, records, branches = archived
    refs = defaultdict(set)
    forced = []
    for ix,*args in records:
        kind = ARCHIVE_KINDS[ix]
        if kind == 'factor':
            face,key = args
            word = -1-face*4**9-key
            ref,_,k = donor_reference(word)
            refs[len(ref)].add((ref,k))
        elif kind == 'cost':
            cost,a,b,c = args
            word = KINDS[cost]*16**3+256*a+16*min(b,c)+max(b,c)
        elif kind == 'square':
            word = None
        else:
            raise ValueError(f'Unexpected ordered cost {kind}')
        forced.append(word)
    for dimension, choices in refs.items():
        if not choices <= set(catalog.donors[dimension]):
            raise ValueError('The full catalog is missing an ordered donor')
    atoms=[]
    masses=[]
    degrees=[]
    constants=[]
    for kind,args,word in ((ARCHIVE_KINDS[k],xs,w) for (k,*xs),w in zip(records,forced)):
        if kind == 'square':
            i,j,a,b = args
            atoms.append(f'.basic (.square {native.index(i)} {native.index(j)} ({a}) ({b}))')
            masses.append((abs(a)+abs(b))**2)
            degrees.append(tuple(2 if r in (i,j) else 0 for r in axes))
            constants.append(0)
        else:
            atoms.append(catalog.guard(axes,native,word))
            masses.append(catalog.guard_bound(axes,word))
            g = p.checker.generator(axes,word)[0]
            degrees.append(tuple(max(m[i] for m in g) for i in range(6)))
            constants.append(g.get((0,)*6,0))
    q=p.sections[axes]
    qdegrees=tuple(max(m[i] for m in q) for i in range(6))
    lines=['import MDO4.RecursiveCatalogOrdered','import MDO4.RecursiveCatalogData','import MDO4.SixSectionData','',
           '/-! One shared matrix guard list on the two opposite orders in row 75. -/','',
           'namespace OMA.MDO4.RecursiveCatalogData','open RecursiveSectionCatalog (Guard)',
           'open RecursiveCatalogOrdered (Weights)','open SectionFactorBudget (PositiveOnBudget)',
           'open SectionPolynomial (Term)','open SixSectionData (axes terms)','',
           'private def orderTable (l : List (ℤ × ℕ)) : List (Term 6) :=',
           '  l.map fun (c,p) => ⟨c, fun i => (p / 10^(5-i.val)) % 10⟩','',
           f'private def guards75 : Fin {len(atoms)} → Guard lib 6 := {vector(atoms)}','',
           'set_option Elab.async false','set_option maxRecDepth 120000','set_option maxHeartbeats 0','']
    native_orders=[]
    for branch,(op,[piece]) in enumerate(branches):
        operation,large,small=op
        if operation!='order':
            raise ValueError('Expected an order chamber')
        alpha,beta=axes.index(large),axes.index(small)
        li,si=native.index(large),native.index(small)
        native_orders.append((li,si))
        denominator=lcm(*( (w+[1,1])[:4][3] for w in piece))
        zero=(0,)*6
        left=Counter({zero:denominator})
        right=[Counter() for _ in atoms]
        for idx,code,n,d in ((w+[1,1])[:4] for w in piece):
            (left if idx==-1 else right[idx])[exponents(code,6)] += n*(denominator//d)
        box=[0]*6
        mass=0
        stack=[(qdegrees,sum(map(abs,q.values())),left)]+list(zip(degrees,masses,right))
        for degree,bound,w in stack:
            if not w:
                continue
            after=list(degree)
            after[beta]+=degree[alpha]
            box=[max(box[i],after[i]+max(n[i] for n in w)) for i in range(6)]
            mass+=bound*2**degree[alpha]*sum(w.values())
        result=vector(table(ordered(w,axes,native)) for w in right)
        left_table=table(ordered(left,axes,native))
        bounds=vector(box[axes.index(i)] for i in native)
        constant = left[zero] - sum(w[zero]*c for w,c in zip(right,constants))
        if constant < 0:
            raise ValueError('The exact ordered remainder has a negative constant')
        anchor=int(constant>0)
        lines += [f'private def order75_{branch} : Weights 6 {len(atoms)} :=',
                  f'  ⟨{left_table},{result},{anchor},{bounds},{mass.bit_length()}⟩','',
                  f'private theorem order75_{branch}_checked :',
                  f'    RecursiveCatalogOrdered.check {li} {si} guards75 order75_{branch} (terms 75) = true := by',
                  '  decide +kernel','']
    li,si=native_orders[0]
    lines += ['theorem row75_pos : PositiveOnBudget (axes 75) (terms 75) :=',
              '  RecursiveCatalogOrdered.section_pos (axes 75) guards75 (by decide +kernel)',
              f'    {li} {si} (by decide) (terms 75) order75_0 order75_1 order75_0_checked order75_1_checked',
              '', 'end OMA.MDO4.RecursiveCatalogData','']
    return '\n'.join(lines)


if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path, help='path to RecursiveCatalogSigns75.lean')
    parser.add_argument('--check', action='store_true', help='compare the generated source')
    args = parser.parse_args()
    text = render()
    if args.check:
        if args.output.read_text(encoding='utf8') != text:
            raise ValueError('The ordered certificate source differs')
    else:
        args.output.write_text(text, encoding='utf8', newline='\n')
    print(len(text.encode('utf8')), 'generated bytes')
