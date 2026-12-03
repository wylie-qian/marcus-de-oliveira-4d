"""Render a shared table of actual ordinary sections for the Lean donor catalog."""

from argparse import ArgumentParser
from collections import defaultdict
from fractions import Fraction
from math import lcm, prod
from pathlib import Path
import json

from RecursiveSectionPrograms import (
    Program, ROWS, cone_terms, donor_reference, ordered, replace_dispatcher, table, vector,
)
from RecursiveSectionSigns import ACTIONS, HERE, Signs, add_scaled, decode_powers, decode_support, require

# Ordinary rows with original-coordinate certificates beyond the seed-free batch.
CONDITIONAL = (14, 29, 37, 40, 43, 44, 48, 50, 55, 71, 76, 77, 80, 86, 94, 100)
CROSSED = (3, 33, 34, 69, 70, 78, 79, 84, 93, 98)

FAMILIES = {3:('Triple',16),4:('Four',40),5:('Five',73)}
ELEMENTARY = {11:(1,5),12:(0,1),16:(0,1),18:(0,1),32:(0,1),36:(0,1),
              59:None,64:None,65:None,81:None,82:None,95:None}


def indices(factors, word):
    result = []
    offset = 0
    for (_, multiplicity), count in zip(factors, decode_powers(word, len(factors), 4)):
        require(0 <= count <= multiplicity, 'Too many copies of a source factor')
        result.extend(range(offset, offset + count))
        offset += multiplicity
    return '[' + ','.join(map(str, result)) + ']'


def signs_for(dimension, index):
    if dimension == 3:
        return f'(fun U => ThreeAxisBudget.evaluate_pos U {index})'
    if dimension == 4:
        return f'(fun U => NineMaximizers.evaluate_pos_table U {index})'
    if dimension == 5:
        return f'(CompactFiveSigns.evaluate_pos {index})'
    raise ValueError(f'Unsupported proper-face dimension {dimension}')


class Catalog:
    def __init__(self, selected):
        self.program = Program()
        data = json.loads((HERE/'recursive-section-signs.json').read_text(encoding='ascii'))
        self.program.proofs.update((decode_support(mask),proof) for mask,proof in data['conditional'])
        donors = defaultdict(set)

        def visit(g):
            if g >= 5*16**3:
                for child in self.program.checker.products[g-5*16**3]:
                    visit(child)
            if g < 0:
                a,_,k = donor_reference(g)
                if len(a) not in FAMILIES:
                    raise ValueError(f'Unrepresented lower face {a}')
                donors[len(a)].add((a,k))
        for j in selected:
            if j in ELEMENTARY:
                continue
            for step in self.program.proofs[self.program.by_id[j]]:
                for g,_,_,_ in cone_terms(step):
                    visit(g)
        self.donors = {d:sorted(cs,key=lambda pair:(self.program.rows[pair[0]][0], pair[1])) for d,cs in donors.items()}
        self.slots = {key:i for entries in self.donors.values() for i,key in enumerate(entries)}

    def guard(self,a,native,g):
        if g < 0:
            face,image,k = donor_reference(g)
            _,order,_,_ = self.program.names(face)
            act = next(r for r,v in enumerate(ACTIONS) if tuple(v[i] for i in face)==image)
            f = vector(native.index(ACTIONS[act][i]) for i in order)
            return f'.face (m := {len(face)}) {act} {f} {self.slots[(face,k)]}'
        if g >= 5*16**3:
            left,right = self.program.checker.products[g-5*16**3]
            return f'.product ({self.guard(a,native,left)}) ({self.guard(a,native,right)})'
        if g >= 4*16**3:
            rem = g-4*16**3
            x,y,z = rem//256,(rem//16)%16,rem%16
            for r,act in enumerate(ACTIONS):
                i,j,k = (act[l] for l in Signs.labels[3])
                if i==x and {j,k}=={y,z}:
                    f = vector(native.index(i) for i in (i,j,k))
                    return f'.cff false {r} {f}'
            raise ValueError(f'CFF labels not found for {a}')
        gcode,_ = self.program.spec(a,native,g)
        return f'.basic ({gcode})'

    def guard_bound(self, a, g):
        if g < 0:
            face,_,k = donor_reference(g)
            factors = self.program.factors[face]
            powers = decode_powers(k,len(factors),4)
            return prod(sum(map(abs,f.values()))**n for (f,_),n in zip(factors,powers))
        if g >= 5*16**3:
            return prod(self.guard_bound(a,h) for h in self.program.checker.products[g-5*16**3])
        return sum(map(abs,self.program.checker.generator(a,g)[0].values()))

    def lower_source(self):
        head = make_header(('RecursiveSectionCatalog','ThreeAxisBudget','NineMaximizers','CompactFiveSigns'),
                           'Common verified lists of reconstructed section divisors.')
        for dim, entries in sorted(self.donors.items()):
            family,n = FAMILIES[dim]
            name = f'{family}SectionData'
            head += [f'private def initial{dim} (j : Fin {n}) : Prefix {dim} :=','  match j.val with']
            for a in sorted({a for a,_ in entries},key=lambda a:self.program.rows[a][0]):
                j,native = self.program.rows[a]
                factors = self.program.factors[a][:-1]
                blocks = [f'repeated {k} ({table(ordered(f,a,native))})' for f,k in factors]
                if blocks:
                    head += [f'  | {j} => '+ ' ++ '.join(blocks)]
            head += ['  | _ => []','']
            slots = []
            for a,k in entries:
                j,_ = self.program.rows[a]
                slots.append(f'⟨{j},{indices(self.program.factors[a],k)}⟩')
            head += [f'private def choices{dim} : Fin {len(entries)} → Choice {n} :=',
                     '  '+vector(slots),'',
                     f'private theorem verify{dim} (i : Fin {len(entries)}) :',
                     f'    checkChoice {name}.terms initial{dim} (choices{dim} i) = true := by',
                     '  fin_cases i <;> decide +kernel','']
            positivity = signs_for(dim, 'j')
            head += [f'private def book{dim} : DonorBook {dim} :=',
                     f'  book {name}.axes {name}.terms initial{dim} choices{dim}',
                     f'    (fun j => {positivity}) verify{dim}','']
        head += ['def lib : Library',*(f'  | {d} => book{d}' for d in sorted(self.donors)),
                 '  | d => empty d','']
        for dim in sorted(self.donors):
            head += [f'instance : NeZero (lib {dim}).count := ⟨by decide +kernel⟩','']
        head += ['end OMA.MDO4.RecursiveCatalogData','']
        return '\n'.join(head)

    def rule(self,j):
        if j in ELEMENTARY:
            pair = ELEMENTARY[j]
            if pair is None:
                return ['.elementary .coefficients']
            return [f'.elementary (.principal {pair[0]} {pair[1]} 2)']
        a = self.program.by_id[j]
        _,native = self.program.rows[a]
        factors = self.program.factors[a]
        steps = self.program.proofs[a]
        weights = cone_terms(steps[-1])
        require(weights,'The selected rows should have cone certificates')
        denom = lcm(*(d for _,_,_,d in weights))
        prefix = []
        for (f,k),step in zip(factors[:-1],steps[:-1]):
            r = f'repeated {k} ({table(ordered(f,a,native))})'
            if step:
                r += f' ({self.program.easy(step,f,a,native)})'
            prefix.append(r)
        original = all(step==0 for step in steps[:-1])
        remainder = factors[-1][0].copy()
        weights_by_guard = defaultdict(dict)
        for g,m,n,d in weights:
            powers = decode_powers(m,len(a),4)
            c = Fraction(n,d)
            add_scaled(remainder,self.program.checker.generator(a,g)[0],-c,powers)
            gu = weights_by_guard[g]
            gu[powers] = gu.get(powers,0)+int(c*denom)
        require(all(c >= 0 for c in remainder.values()),f'Incorrect compact cone remainder for row {j}')
        anchor = int(remainder.get((0,)*len(a),0)>0)
        gs = []
        ts = []
        for g,w in weights_by_guard.items():
            gs.append(self.guard(a,native,g))
            t = f'({table(ordered(w,a,native))})'
            ts.append(t)
        lines = []
        p = ' ++ '.join(prefix)
        combo = f'{vector(gs)},⟨{denom},{vector(ts)},{anchor}⟩'
        if original:
            # Bound each source expression before a possible cancellation between summands.
            common = [f for f,k in factors[:-1] for _ in range(k)]
            q = self.program.sections[a]
            boxes = [tuple(max(m[i] for m in q) for i in range(6))]
            common_bound = prod(sum(map(abs,f.values())) for f in common)
            bound = denom*sum(map(abs,q.values()))+anchor
            for g,w in weights_by_guard.items():
                source = self.program.checker.generator(a,g)[0]
                boxes.append(tuple(sum(max(m[i] for m in b) for b in [*common,w,source])
                                   for i in range(6)))
                bound += common_bound*sum(map(abs,w.values()))*self.guard_bound(a,g)
            degree = tuple(max(row[a.index(i)] for row in boxes) for i in native)
            bits = max(1,bound.bit_length())
            tables = '['+','.join(table(ordered(f,a,native)) for f in common)+']'
            lines += [f'.direct ⟨{combo},{tables},{vector(degree)},{bits}⟩']
        else:
            lines += [f'.factored ({p}) ⟨{combo},[],(fun _ => 0),0⟩']
        return lines

    def rows(self, name, selected):
        head = make_header(('RecursiveCatalogData','SixSectionData'),
                           'Original-coordinate sections using one common strict budget checker.')
        n=len(selected)
        head+=['open SixSectionData (axes terms)', '',
               f'def indices{name} : Fin {n} → Fin 103 := {vector(selected)}','',
               f'def rules{name} : Fin {n} → Rule lib 6 := ![']
        for i,j in enumerate(selected):
            lines = self.rule(j)
            head.extend('  '+s for s in lines[:-1])
            head.append('  '+lines[-1]+(',' if i+1<n else ']'))
        head += ['',f'private abbrev test{name} (i : Fin {n}) : Prop :=',
                 f'  (rules{name} i).check (axes (indices{name} i)) (terms (indices{name} i)) = true','']
        for i in range(n):
            head += [f'private theorem verify{name}_{i} : test{name} {i} := by decide +kernel','']
        head += [f'private theorem verify{name} (i : Fin {n}) : test{name} i := by',
                 '  fin_cases i', *(f'  · exact verify{name}_{i}' for i in range(n)), '',
                 f'theorem signs{name} (i : Fin {n}) : PositiveOnBudget (axes (indices{name} i)) (terms (indices{name} i)) :=',
                 f'  (rules{name} i).positive _ _ (verify{name} i)','','end OMA.MDO4.RecursiveCatalogData','']
        return '\n'.join(head)


def make_header(imports, desc):
    return [*(f'import MDO4.{s}' for s in imports),'',f'/-! {desc} -/','',
            'namespace OMA.MDO4.RecursiveCatalogData','',
            'open RecursiveSectionCatalog',
            'open RecursiveSectionProgram (Prefix table repeated)',
            'open SectionFactorBudget (PositiveOnBudget)', '',
            'set_option Elab.async false', 'set_option maxRecDepth 90000',
            'set_option maxHeartbeats 0','']


def rewire_dispatcher(source, groups):
    """Replace only the ordinary branches supplied by the checked catalog."""
    ids = [j for group in groups.values() for j in group]
    retained = ''.join(line for line in source.splitlines(keepends=True)
                       if not line.startswith('import MDO4.RecursiveCatalogSigns'))
    updated = replace_dispatcher(retained, ids)
    imports = ''.join(f'import MDO4.RecursiveCatalogSigns{k}\n' for k in groups)
    for k, batch in groups.items():
        for i, j in enumerate(batch):
            before = f'· exact RecursiveSixSigns.row6_{j}_pos'
            require(updated.count(before) == 1, f'Expected one ordinary branch for row {j}')
            updated = updated.replace(before, f'· exact RecursiveCatalogData.signs{k} {i}', 1)
    legacy = 'import MDO4.RecursiveSixSigns\n' if 'RecursiveSixSigns.' in updated else ''
    return updated.replace('import MDO4.RecursiveSixSigns\n', imports + legacy, 1)


if __name__=='__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('output',type=Path)
    parser.add_argument('--rows',type=int,nargs='+')
    parser.add_argument('--retain',type=int,nargs='*',default=[],help='leave these rows on the existing dispatcher')
    parser.add_argument('--dispatcher',type=Path,help='also reproduce the selected ordinary branch substitutions')
    parser.add_argument('--check', action='store_true', help='compare against the generated sources')
    args=parser.parse_args()
    covered = set(ROWS+CONDITIONAL+CROSSED) | ELEMENTARY.keys()
    rows = tuple(args.rows or sorted(covered))
    require(len(set(rows)) == len(rows) and set(rows) <= covered, 'Expected distinct covered rows')
    require(set(args.retain) <= set(rows), 'Retained rows must be in the input catalog')
    catalog=Catalog(rows)
    output={'RecursiveCatalogData':catalog.lower_source()}
    groups = {}
    for k in range(0,len(rows),6):
        name=str(k//6)
        batch = tuple(j for j in rows[k:k+6] if j not in args.retain)
        if batch:
            groups[name] = batch
            output['RecursiveCatalogSigns'+name]=catalog.rows(name,batch)
    if args.dispatcher is not None:
        require(groups, 'At least one replacement is needed')
        output['RectangleRemainderSigns'] = rewire_dispatcher(args.dispatcher.read_text(encoding='utf8'),groups)
    if not args.check:
        args.output.mkdir(exist_ok=True, parents=True)
    for name, text in output.items():
        path = args.output/(name+'.lean')
        if args.check:
            require(path.read_text(encoding='utf8') == text, f'Source differs for {name}')
        else:
            path.write_text(text, encoding='utf8', newline='\n')
    print(sum(map(len,groups.values())),'rows with',sum(map(len,catalog.donors.values())), 'donor choices;',
          sum(len(body.encode('utf8')) for body in output.values()),'bytes generated.')
