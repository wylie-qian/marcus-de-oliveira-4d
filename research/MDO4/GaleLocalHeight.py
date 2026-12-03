"""Verify local polynomial multipliers for the two scalar height equations."""

from collections import Counter
from hashlib import sha256

from flint import fmpz_mpoly_ctx

from GaleMatchingPolynomial import (
    BASIS, BLOCKS, DIGEST, PERMS, certificate_data, exact_quotient, exceptional_value,
    height_coefficients, normalized_directions, read_sections, representatives, require,
)


def section(axes):
    ctx = fmpz_mpoly_ctx.get(tuple(f'x{i}' for i in axes))
    gap = [ctx.constant(exceptional_value(PERMS[t], 1)) for t in BASIS]
    for x, axis in zip(ctx.gens(), axes):
        rows, columns = BLOCKS[axis]
        for j, t in enumerate(BASIS):
            if {PERMS[t][r] for r in rows} == set(columns):
                gap[j] += x
    k, h, ell, (a, b, c, e) = height_coefficients(gap)
    require(k.to_dict().get((0,)*len(axes)) == 1, 'unit constant term of the local quadratic')
    require(ell == -1-sum(x for x,i in zip(ctx.gens(),axes) if i in (1,11,12)),
            'selected matching on this section')
    d = exact_quotient(c, k)
    f = exact_quotient(e, k*k)
    q = exact_quotient(k*a+h*b+h*h*d+h**3*f, -12*ell)
    z0, z1, z2 = b+h*d+h*h*f, c+k*h*f, e
    # At every height t, 3*K*R(t) + 72*ell*q = (3*K*t-C)*(z0+t*z1+t^2*z2).
    # The original K,C equal 2*k,6*h, respectively.
    require((k*a+12*ell*q, k*b, k*c, k*e) ==
            (-h*z0, k*z0-h*z1, k*z1-h*z2, k*z2), 'four local height coefficients')
    for j, z in enumerate((z0,z1,z2)):
        require(all(sum(m) <= 7-j for m,_ in z.terms()), 'total degree of the multiplier')
    return q, (z0,z1,z2)


def terms(poly):
    return sorted((tuple(map(int,m)),int(v)) for m,v in poly.terms())


def verify():
    actions, _, _ = normalized_directions(certificate_data())
    published = {tuple(axes): dict(row) for batch in read_sections().values() for axes,row in batch}
    q_digest, z_digest = sha256(), sha256()
    seen, counts = set(), Counter()
    largest = [0,0,0]
    for size in range(7):
        for axes in representatives(actions, size):
            q, z = section(axes)
            q_terms = terms(q)
            q_digest.update((repr((axes,q_terms))+'\n').encode('ascii'))
            z_lists = tuple(terms(p) for p in z)
            z_digest.update((repr((axes,z_lists))+'\n').encode('ascii'))
            if axes in published:
                require(dict(q_terms) == published[axes], f'published section {axes}')
                seen.add(axes)
            for i,p in enumerate(z):
                largest[i] = max(largest[i],len(p))
            counts[size] += 1
    for axes in sorted(set(published)-seen):
        q, _ = section(axes)
        require(dict(terms(q)) == published[axes], f'published choice of representative {axes}')
        seen.add(axes)
    require(seen == set(published) and len(seen) == 216, 'all stored sections')
    require(q_digest.hexdigest() == DIGEST, 'independent determinant comparison on all sections')
    require(list(counts.values()) == [1,3,9,25,51,81,106], 'canonical support counts')
    print(f'{sum(counts.values())} complete local identities and {len(seen)} original Lean section tables.')
    print(f'Maximum multiplier coefficient lengths at heights 0, 1, 2: {largest}.')
    print(f'All section multipliers, SHA-256 {z_digest.hexdigest()}.')


if __name__ == '__main__':
    verify()
