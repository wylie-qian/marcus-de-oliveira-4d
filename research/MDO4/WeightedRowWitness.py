"""Verify the four-row Hadamard test against the fixed all-orders relaxed law."""
from itertools import permutations
from math import prod

from IsoclinicGlobal import require
from RelaxedWitness import NUMERATORS, WEIGHT_DENOMINATOR


ROWS = ((2,1,3,-2), (1,2,-2,3), (1,-3,-5,1), (3,-1,-1,5))


RETAINED = ((1,1,1,1), (0,3,-3,-2), (0,1,6,1), (1,0,0,0))


def check(rows, expected_mean, expected_energies, expected_gap):
    terms = tuple(zip(permutations(range(4)), NUMERATORS, strict=True))
    mean = sum(n*prod(rows[i][j] for i,j in enumerate(p)) for p,n in terms)
    energies = tuple(sum(n*row[p[i]]**2 for p,n in terms) for i,row in enumerate(rows))
    require(mean == expected_mean and energies == expected_energies, "The integer row moments differ")
    gap = (mean * WEIGHT_DENOMINATOR)**2 - prod(energies)
    require(gap == expected_gap and gap > 0, "The strict weighted row violation differs")
    print(f"mean numerator {mean}, row numerators {energies}, cleared squared gap {gap}")


def verify():
    check(ROWS,-38948,(18381,18381,21064,21064),1788343718916544)
    energies = (10000,13663,11526,1203)
    for k in range(4):
        rows = tuple(tuple(RETAINED[i^k][j^k] for j in range(4)) for i in range(4))
        require(rows[k] == (1,1,1,1), "The deleted row must have constant multiplier")
        check(rows,-4359,tuple(energies[i^k] for i in range(4)),5606851860000)


if __name__ == "__main__":
    verify()
