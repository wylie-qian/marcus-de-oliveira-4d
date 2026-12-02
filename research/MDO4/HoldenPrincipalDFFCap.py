"""Check a two-chart certificate for the three-principal DFF section."""

from collections import Counter
from itertools import combinations, combinations_with_replacement
import json
from math import comb

from FiveChamberData import HERE, lower_witness
from HoldenDoubleCap import A, T, C, F, G, H, ONE, check_cone, crossed, product, spectral
from HoldenFiveCycles import add, divide_exact, multiply, scale
from IsoclinicGlobal import require
from SixChamberData import load_inputs


ROW = 4
ORDER = (2, 0, 1, 3, 7, 8)


def data():
    tables, actions, _, _, _ = load_inputs()
    axes, table = tables[6][ROW]
    require(set(axes) == set(ORDER), "Incorrect three-principal support")
    order = tuple(axes.index(i) for i in ORDER)
    source = {tuple(e[i] for i in order): c for e,c in table.items()}
    quotient = divide_exact(source, add(ONE,H))
    face = {(e[0],*e[3:]): c for e,c in quotient.items() if e[1] == e[2] == 0}
    r, j, _, _, _ = lower_witness((2,3,7,8),face,tables,actions)
    require((r,j) == (4,28), "The enlarged four-axis anchor changed")
    return quotient


def lift_all(q):
    delta = add(ONE, product(A,add(T,C)))
    D = max(sum(e[1:]) for e in q)
    powers = [ONE]
    for _ in range(D):
        powers.append(multiply(powers[-1],delta))

    def partial(omitted):
        return add(*(multiply({e:c},powers[D-sum(e[1:])]) for e,c in q.items()
                     if all(not e[i] for i in omitted)))

    full = partial(())
    anchor = {e:c for e,c in full.items() if e[1] == e[2] == 0}
    return delta, full, partial((3,4,5)), anchor


def shift_a(q):
    out = Counter()
    for (k,*p), c in q.items():
        for i in range(k+1):
            out[i,*p] += c*comb(k,i)
    return {e:c for e,c in out.items() if c}


def bounded_a(q):
    degree = max(e[0] for e in q)
    out = Counter()
    for (k,*p), c in q.items():
        for i in range(degree-k+1):
            out[k+i,*p] += c*comb(degree-k,i)
    return {e:c for e,c in out.items() if c}


def squares():
    for p,q in combinations((A,T,C,F,G,H,ONE),2):
        diff = add(p,scale(q,-1))
        yield multiply(diff,diff)


def generators():
    q = data()
    delta, target, principal_anchor, anchor = lift_all(q)
    pair = add(product(delta,delta),scale(product(T,C),-1))
    pair_squared = add(product(delta,delta,delta,delta),scale(product(T,T,C,C),-1))
    principal = add(delta,product(add(scale(A,2),scale(ONE,-1)),T,C))
    first_star = add(product(delta,add(ONE,product(A,C))),scale(product(T,C),-1))
    second_star = add(product(delta,add(ONE,product(A,T))),scale(product(T,C),-1))

    # The ordinary nonprincipal positions are F=singleton, G=first crossed and H=second crossed here.
    ordinary = [add(F,G,scale(product(A,F,G),-1)),crossed(A,G,H),spectral(A,G,H),
                crossed(A,G,add(H,F)),spectral(A,G,add(H,F))]
    lower = [pair_squared,product(add(delta,T),add(delta,C),pair),
             product(pair_squared,add(ONE,G),add(ONE,G),add(ONE,H)),principal,
             product(add(ONE,G),spectral(A,G,H)),pair,first_star,second_star]
    high_generators = [*ordinary,anchor,*squares()]
    low_generators = [*ordinary,*lower,*squares()]
    return target, anchor, principal_anchor, high_generators, low_generators


def verify():
    target, large_anchor, small_anchor, large, small = generators()
    payload = json.loads((HERE / "principal-dff-cap.json").read_text(encoding="utf8"))
    for name, transform, anchor, sources in (("large",shift_a,large_anchor,large),
                                             ("small",bounded_a,small_anchor,small)):
        k, weights = payload[name]
        require(k > 0, "Missing positive anchor multiplier")
        images = [*(transform(p) for p in sources),*squares()]
        images.extend(multiply(p,q) for p,q in combinations_with_replacement(images[:11],2))
        check_cone(transform(add(scale(target,k),scale(anchor,-1))),images,weights)
    print("Verified the two exact principal DFF charts for six-axis row 4.")


if __name__ == "__main__":
    verify()
