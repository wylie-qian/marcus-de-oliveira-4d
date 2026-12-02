"""Check the spin and tensor identities for the singleton and crossed-pair bound."""

from math import prod

from HoldenTriples import BLOCKS, det2
from IsoclinicGlobal import CONTACTS, LABELS, dot, require
from IsoclinicGlobalClassical import lattice
from QuaternionFacet import spin_entry


AXES = (3, 9, 11)


def moment(tensor, flips, signs):
    return sum((-1)**((i & signs).bit_count())*tensor[i]*tensor[i ^ flips] for i in range(8))


def discriminant(tensor):
    left, right = tensor[:4], tensor[4:]
    cross = det2([a+b for a,b in zip(left,right)])-det2(left)-det2(right)
    return cross**2-4*det2(left)*det2(right)


def verify():
    require(tuple(CONTACTS[i] for i in AXES) == ("1423", "4312", "2341"),
            "Incorrect crossed-budget labels")
    require(tuple(BLOCKS[i] for i in AXES) ==
            (((0,), (0,)), ((0,2), (0,3)), ((0,3), (0,1))), "Incorrect block masses")
    entries = [[tuple(spin_entry(i,j)) for j in LABELS] for i in LABELS]
    count = 0
    for point in lattice(8,4):
        q, r = point[:4], point[4:]
        a, b, c, d = q
        t, u, v, w = r
        qnorm, rnorm = dot(q,q), dot(r,r)
        U = [[sum(sign*q[i]*r[j] for i,j,sign in entry) for entry in row] for row in entries]
        require(U[0][0] == dot(q,r), "Incorrect diagonal entry")
        require(det2((U[0][0],U[0][3],U[2][0],U[2][3])) ==
                -(a*b-c*d)*rnorm-(t*u-v*w)*qnorm, "Incorrect first crossed minor")
        require(det2((U[0][0],U[0][1],U[3][0],U[3][1])) ==
                -(a*c-b*d)*rnorm-(t*v-u*w)*qnorm, "Incorrect second crossed minor")
        tensor = (-a,w,v,b,u,c,d,-t)
        transformed = tuple(sum((-1)**((i & j).bit_count())*tensor[j] for j in range(8))
                            for i in range(8))
        # The integer Hadamard matrix omits the scale 1/sqrt(8).
        require(moment(tensor,0,7) == qnorm-rnorm and moment(tensor,7,0) == 2*dot(q,r),
                "Incorrect parity or diagonal tensor moment")
        require(moment(tensor,3,0) == -2*(a*b-c*d+t*u-v*w) and
                moment(tensor,5,0) == -2*(a*c-b*d+t*v-u*w), "Incorrect pair tensor moment")
        for flips, signs in ((0,7),(7,0),(0,3),(0,5)):
            require(moment(transformed,flips,signs) == 8*moment(tensor,signs,flips),
                    "Incorrect Hadamard action on a tensor moment")
        phi = 2*(prod(q)+prod(r))-sum((i*j)**2 for i,j in zip(q,r))
        require(discriminant(tensor) == -2*phi-dot(q,r)**2, "Incorrect tensor discriminant")
        require(discriminant(transformed) == 64*discriminant(tensor),
                "Incorrect Hadamard action on the determinant pencil")
        count += 1
    require(count == 495, "Incorrect interpolation grid size")
    print("Verified the crossed minors and the Hadamard identities at 495 exact points.")


if __name__ == "__main__":
    verify()
