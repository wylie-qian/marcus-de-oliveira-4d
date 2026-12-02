"""Replay the three rational charts of six-axis matching section 22."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
import json
from math import comb

from FiveChamberData import HERE, physical_actions
from HoldenChambers import change_coordinates
from HoldenDoubleCap import chart as high_chart
from HoldenFiveCycles import add, multiply, scale
from IsoclinicGlobal import require
from SixChamberData import load_inputs


AXES = (0, 1, 3, 4, 9, 11)
ONE = {(0,)*6: 1}
A, T, C, D, E, F = ({tuple(int(i == j) for i in range(6)): 1} for j in range(6))
DELTA = add(ONE, multiply(A,T))


def product(*polynomials):
    value = ONE
    for p in polynomials:
        value = multiply(value,p)
    return value


def delta_expand(p, indices):
    """Substitute x_i/(1+at) on the indicated axes and clear the common denominator."""
    degree = max(sum(e[i] for i in indices) for e in p)
    result = Counter()
    for e, v in p.items():
        missing = degree - sum(e[i] for i in indices)
        for k in range(missing+1):
            h = list(e)
            h[0] += k
            h[1] += k
            result[tuple(h)] += v*comb(missing,k)
    return {e: v for e,v in result.items() if v}


def joint(a,f,g):
    return add(f,g,scale(product(a,f,g),-1))


def crossed(a,f,g):
    h = product(add(ONE,f),add(ONE,g))
    delta = add(h,a,scale(product(a,f,g),-1))
    psi = add(product(add(multiply(a,a),a,ONE),add(f,g)),a,ONE,
              product(add(ONE,a,scale(multiply(a,a),-2)),f,g))
    return delta, psi, multiply(h,psi)


def lift(p, indices):
    return {tuple(e[indices.index(i)] if i in indices else 0 for i in range(6)):v
            for e,v in p.items()}


def sources(tables, q):
    """Each signed generator comes from a physical budget with the indicated minor labels."""
    g = {'DCF_C':joint(A,C,E), 'DCF_D':joint(A,D,E), 'DCF_merged':joint(A,add(C,D),E),
         'cap':add(DELTA,scale(multiply(T,C),-1))}
    actions = physical_actions()
    def physical(source, target):
        require(any(tuple(h[i] for i in source) == target for h in actions),
                'Unverified physical axis transport for ' + str(target))
    for labels, image in [((0,3,9),(0,3,9)), ((0,3,9),(0,4,9)), ((0,3,9),(1,3,11)),
                          ((9,3,4),(9,3,4)), ((3,9,11),(3,9,11)),
                          ((0,3,4,9),(0,3,4,9)), ((0,3,4,9),(0,4,3,9)),
                          ((0,3,9,11),(0,3,9,11)), ((0,3,9,11),(1,3,11,9))]:
        physical(labels,image)
    groups = [('CCF',(E,C,D)), ('CFF',(C,E,F)), ('CCF_CD',(E,C,add(D,A))),
              ('CCF_DC',(E,D,add(C,A))), ('CFF_A',(C,E,add(F,A))),
              ('CFF_B',(C,F,add(E,T)))]
    for label, args in groups:
        for kind, p in zip(('delta','psi','weightedPsi'),crossed(*args),strict=True):
            g[label+'_'+kind] = delta_expand(p,(1,)) if label == 'CFF_B' else p
    for side, coordinates in [('A',(A,C,D,E,F,ONE)), ('B',(T,C,D,E,F,ONE))]:
        for i,j in combinations(range(6),2):
            diff = add(coordinates[i],scale(coordinates[j],-1))
            square = multiply(diff,diff)
            g[f'square{side}{i}{j}'] = delta_expand(square,(1,)) if side == 'B' else square
    for indices, row in [((0,2,4),8), ((2,3,4),15), ((0,2,3,4),14)]:
        axes,p = tables[len(indices)][row]
        require(axes == tuple(AXES[i] for i in indices),'Lower face axes changed')
        reduced = {e:v for e,v in q.items() if all(not k or i in indices for i,k in enumerate(e))}
        require(lift(p,indices) == reduced,'Lower face table mismatch')
        g['face'+'_'.join(str(a) for a in axes)] = reduced
    return g


def slice_at(p, degree):
    return {e[:-1]:v for e,v in p.items() if e[-1] == degree}


def remainder(target, generators, terms):
    p = Counter(target)
    size = len(next(iter(target)))
    for name,shift,number in terms:
        require(name in generators and len(shift)==size and all(type(i) is int and i>=0 for i in shift),
                'Invalid generator or monomial shift')
        coefficient = Fraction(number)
        require(coefficient>0,'The conic multiplier must be positive')
        for e,v in generators[name].items():
            p[tuple(i+j for i,j in zip(shift,e,strict=True))] -= coefficient*v
    require(min(p.values())>=0,'The conic identity has a negative coefficient')
    return {e:v for e,v in p.items() if v}


def verify():
    tables = load_inputs()[0]
    axes,q = tables[6][22]
    require(axes == AXES and max(e[-1] for e in q) == 2,'Six-axis polynomial changed')
    require(tables[5][7] == (AXES[:-1],slice_at(q,0)),'Five-axis anchor changed')
    raw = sources(tables,q)
    data = json.loads((HERE/'mixed-cap-weights.json').read_text(encoding='utf8'))
    require(set(data)=={'smallE','largeE','high'},'Expected three charts')
    for label,kind in [('smallE','upper'),('largeE','lower')]:
        require(len(data[label])==2,'Both spectator slopes are required')
        def transform(p):
            return change_coordinates(p,list(range(5)),(kind,4,1)) if p else p
        generators = {name:transform(slice_at(p,0)) for name,p in raw.items()}
        for k,weights in enumerate(data[label],1):
            target = transform(delta_expand(slice_at(q,k),range(1,5)))
            remainder(target,generators,weights)
    controls = {name:high_chart(raw[name]) for name,_,_ in data['high']}
    target = high_chart(delta_expand(q,range(1,6)))
    r = remainder(target,controls,data['high'])
    require(r.get((0,2,0,0,0,0),0)==1,'The high-region strict t-squared term changed')
    print('Checked four low-region slopes and a high-region numerator with',
          len(target),'terms and a strict t-squared remainder.')


if __name__ == '__main__':
    verify()
