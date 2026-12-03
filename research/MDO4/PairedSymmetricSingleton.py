"""Verify the symmetric singleton slice of six-axis section 2."""

from functools import lru_cache
from itertools import product as cartesian_product

from BlockCone import row_reduce
from HoldenTriples import BLOCKS
from IsoclinicGlobal import BASIS, PERMS, exceptional_value, require
from PairedImaginaryWitnesses import apply, hessian_coefficients
from SectionTree import read_sections


class Polynomial:
    """Sparse integer coefficients with six independent eight-bit exponent slots."""

    def __init__(self, terms, degree):
        self.terms = {m:c for m,c in terms.items() if c}
        self.degree = degree

    @staticmethod
    def constant(n):
        return n if isinstance(n, Polynomial) else Polynomial({0:n}, 0)

    def __add__(self, other):
        other = self.constant(other)
        row = self.terms.copy()
        for m, c in other.terms.items():
            row[m] = row.get(m, 0) + c
        return Polynomial(row, max(self.degree, other.degree))

    __radd__ = __add__

    def __neg__(self):
        return Polynomial({m:-c for m,c in self.terms.items()}, self.degree)

    def __sub__(self, other):
        return self + (-self.constant(other))

    def __rsub__(self, other):
        return self.constant(other) + (-self)

    def __mul__(self, other):
        other = self.constant(other)
        degree = self.degree + other.degree
        require(degree < 256, 'Exponent slots must be free of carries')
        terms = {}
        for i, a in self.terms.items():
            for j, b in other.terms.items():
                k = i + j
                terms[k] = terms.get(k,0) + a*b
        return Polynomial(terms, degree)

    __rmul__ = __mul__

    def __pow__(self, exponent):
        result = ONE
        for _ in range(exponent):
            result *= self
        return result

    def derivative(self, axis):
        unit = 1 << (8*axis)
        return Polynomial({m-unit:c*k for m,c in self.terms.items() if (k := exp(m,axis))},
                          max(self.degree-1,0))

    def __bool__(self):
        return bool(self.terms)


def exp(m, i):
    return (m >> (8*i)) & 255


def product(values):
    z = ONE
    for v in values:
        z *= v
    return z


ONE = Polynomial({0:1}, 0)
ZERO = Polynomial({}, 0)
X = tuple(Polynomial({1 << (8*i):1}, 1) for i in range(6))
a,b,c,d,f,height = X


# Packed exponents within each entry are base eight in the order a,b,c,d.
FACTORS = (
    """
    2:1 10:2 18:1 66:2 82:-2 130:1 138:-2 146:-3 513:-2 514:4 521:-2
    522:6 530:2 577:-2 578:6 586:4 593:2 594:-2 642:2 649:2 650:-2 657:2
    658:-4 1024:1 1025:-4 1026:6 1033:-6 1034:6 1042:1 1089:-6 1090:6 1096:-2 1097:-4
    1098:8 1105:2 1154:1 1161:2 1168:1 1536:4 1538:4 1545:-6 1546:2 1601:-6 1602:2
    1608:-4 1609:-4 1610:4 2048:6 2049:4 2050:1 2057:-2 2113:-2 2120:-2 2560:4 2561:2
    3072:1
    """,
    """
    10:-1 18:-4 26:-6 34:-4 42:-1 74:-3 81:-1 82:-11 89:-3 90:-15 97:-3
    98:-9 105:-1 106:-2 138:-3 145:-1 146:-10 153:-4 154:-12 161:-5 162:-6 169:-2
    170:-1 202:-1 209:1 210:-3 217:1 218:-3 225:-1 226:-1 233:-1 273:1 281:2
    289:1 521:3 522:-4 529:9 530:-13 537:9 538:-15 545:3 546:-7 554:-1 585:6
    586:-11 592:1 593:16 594:-33 600:2 601:13 602:-35 608:1 609:2 610:-15 617:-1
    618:-2 649:3 650:-10 656:2 657:6 658:-27 664:4 665:1 666:-25 672:2 673:-4
    674:-9 681:-2 682:-1 714:-3 720:1 722:-7 728:2 729:-1 730:-5 736:1 737:-2
    738:-1 745:-1 785:1 793:2 801:1 1025:-1 1032:-2 1033:6 1034:-6 1040:-4 1041:19
    1042:-15 1048:-2 1049:16 1050:-12 1057:4 1058:-3 1089:-2 1096:-6 1097:12 1098:-15 1104:-10
    1105:38 1106:-36 1112:-3 1113:32 1114:-28 1120:1 1121:8 1122:-7 1153:-1 1160:-4 1161:6
    1162:-12 1168:-3 1169:15 1170:-26 1176:4 1177:10 1178:-18 1184:3 1185:2 1186:-4 1226:-3
    1232:3 1233:-4 1234:-5 1240:5 1241:-6 1242:-2 1248:2 1249:-2 1536:3 1537:-4 1544:1
    1545:-3 1546:-4 1552:-5 1553:6 1554:-7 1560:-3 1561:6 1562:-3 1569:1 1600:3 1601:-7
    1608:-11 1609:1 1610:-9 1616:-25 1617:24 1618:-17 1624:-11 1625:18 1626:-8 1633:2 1665:-3
    1672:-12 1673:4 1674:-6 1680:-18 1681:15 1682:-11 1688:-6 1689:9 1690:-5 1697:1 1738:-1
    1744:2 1745:-3 1746:-1 1752:2 1753:-3 2048:12 2049:-6 2056:17 2057:-15 2058:-1 2064:4
    2065:-9 2066:-1 2072:-1 2073:-1 2112:11 2113:-9 2120:4 2121:-12 2122:-2 2128:-13 2130:-3
    2136:-5 2137:1 2177:-3 2184:-12 2185:2 2186:-1 2192:-17 2193:9 2194:-2 2200:-4 2201:2
    2560:18 2561:-4 2568:25 2569:-12 2576:7 2577:-5 2624:15 2625:-5 2632:19 2633:-9 2640:3
    2641:-3 2689:-1 2696:-4 2697:1 2704:-4 2705:2 3072:12 3073:-1 3080:13 3081:-3 3088:2
    3136:9 3137:-1 3144:12 3145:-2 3152:2 3584:3 3592:2 3648:2 3656:2
    """,
    """
    2:1 10:4 18:6 26:4 34:1 66:4 74:14 82:18 90:10 98:2 130:6
    138:18 146:19 154:8 162:1 194:4 202:10 210:8 218:2 258:1 266:2 274:1
    513:-2 514:4 521:-6 522:14 529:-6 530:18 537:-2 538:10 546:2 577:-6 578:14
    585:-20 586:44 593:-22 594:50 601:-8 602:24 610:4 641:-6 642:18 649:-22 650:50
    657:-26 658:48 665:-10 666:18 674:2 705:-2 706:10 713:-8 714:24 721:-10 722:18
    729:-4 730:4 770:2 778:4 786:2 1024:1 1025:-4 1026:6 1032:2 1033:-12 1034:18
    1040:1 1041:-12 1042:19 1049:-4 1050:8 1058:1 1088:2 1089:-12 1090:18 1096:4 1097:-40
    1098:52 1104:2 1105:-42 1106:52 1113:-14 1114:20 1122:2 1152:1 1153:-12 1154:19 1160:2
    1161:-42 1162:52 1168:1 1169:-44 1170:46 1177:-14 1178:14 1186:1 1217:-4 1218:8 1225:-14
    1226:20 1233:-14 1234:14 1241:-4 1242:2 1282:1 1290:2 1298:1 1536:4 1537:4 1538:4
    1544:6 1545:4 1546:10 1552:2 1553:-2 1554:8 1561:-2 1562:2 1600:6 1601:4 1602:10
    1608:8 1609:-4 1610:28 1616:2 1617:-14 1618:24 1625:-6 1626:6 1664:2 1665:-2 1666:8
    1672:2 1673:-14 1674:24 1681:-16 1682:20 1689:-4 1690:4 1729:-2 1730:2 1737:-6 1738:6
    1745:-4 1746:4 2048:6 2049:16 2050:1 2056:6 2057:24 2058:2 2064:1 2065:8 2066:1
    2112:6 2113:24 2114:2 2120:4 2121:36 2122:6 2129:10 2130:4 2176:1 2177:8 2178:1
    2185:10 2186:4 2194:4 2560:4 2561:14 2568:2 2569:18 2577:4 2624:2 2625:18 2633:24
    2641:4 2689:4 2697:4 3072:1 3073:4 3081:4 3137:4 3145:4
    """,
)


def unpack(text):
    out = {}
    degree = 0
    for item in text.split():
        m, z = map(int, item.split(':'))
        powers = tuple((m >> (3*i)) & 7 for i in range(4))
        key = sum(k << (8*j) for j,k in enumerate(powers))
        require(0 <= m < 8**4 and key not in out and z != 0, 'Malformed factor table')
        out[key] = z
        degree = max(degree, sum(powers))
    return Polynomial(out, degree)


def hessian(values):
    return [[sum((c*values[i] for i,c in entries), ZERO) for entries in row]
            for row in hessian_coefficients()]


def determinant(matrix):
    """Expand rows in sparse order, sharing all subdeterminants with the same columns."""
    n = len(matrix)
    order = sorted(range(n), key=lambda i: sum(bool(p) for p in matrix[i]))
    sign = (-1)**sum(i>j for k,i in enumerate(order) for j in order[k+1:])

    @lru_cache(maxsize=None)
    def det(mask):
        if not mask:
            return ONE
        row = matrix[order[n-mask.bit_count()]]
        result = ZERO
        s = 1
        bits = mask
        while bits:
            bit = bits & -bits
            column = bit.bit_length()-1
            if row[column]:
                result += s*row[column]*det(mask^bit)
            s = -s
            bits ^= bit
        return result

    return sign*det((1<<n)-1)


def bilinear(M, u, v):
    return sum((u_i*z for u_i,z in zip(u,apply(M,v),strict=True) if u_i), ZERO)


def congruence(M, basis):
    return [[bilinear(M, u, v) for v in basis] for u in basis]


def substitute(p, numerators, denominators, degrees):
    """Evaluate a rational substitution after clearing all specified denominators."""
    width = len(numerators)
    require(width==len(denominators)==len(degrees), 'Substitution dimensions')
    for m in p.terms:
        require(all(exp(m,i)<=n for i,n in enumerate(degrees)), 'Insufficient denominator clearing')
        require(all(exp(m,i)==0 for i in range(width,6)), 'Unexpected remaining variable')
    values = [[u**i*v**(n-i) for i in range(n+1)]
              for u,v,n in zip(numerators,denominators,degrees,strict=True)]
    return sum((c*product(a[exp(m,i)] for i,a in enumerate(values)) for m,c in p.terms.items()), ZERO)


def size(p, variables):
    return [max(exp(m,i) for m in p.terms) for i in range(variables)]


def positive_coefficients(p):
    require(bool(p) and all(z>0 for z in p.terms.values()), 'Strict positivity from nonnegative coefficients')


def positive_at_faces(p, degrees, ordered=False):
    positive_coefficients(p)
    # The three bounded coordinates may be zero, strictly interior, or one.
    # In their homogeneous charts these choices select the lowest, all, or highest exponents.
    for face in cartesian_product(range(3), repeat=3):
        if ordered and face[1]==2 and face[2]!=0:
            # When the smaller coordinate is one, both are one and z=0 suffices.
            continue
        require(any(all(s==1 or exp(m,j)==(0 if s==0 else degrees[j]) for j,s in enumerate(face))
                    for m in p.terms), f'Maintain strict positivity at face {face}')


def ordered_sign(p, swapped):
    """Order b,c and write d as one plus their minimum and a positive parameter."""
    x,y,z,t = a,b,c,d
    small = y
    large = y+(1+y)*z
    small_den, large_den = 1+y,(1+y)*(1+z)
    if swapped:
        small,large = large,small
        small_den,large_den = large_den,small_den
    numerators=(x,small,large,1+2*y+(1+y)*t)
    denominators=(1+x,small_den,large_den,1+y)
    degrees = size(p,4)
    cleared = substitute(p,numerators,denominators,degrees)
    positive_at_faces(cleared,(degrees[0],sum(degrees[1:]),degrees[1 if swapped else 2]),ordered=True)


def verify_root():
    axes,terms = read_sections()[6][2]
    require(axes==(0,1,2,3,4,9), 'The canonical coefficient order of row 2 must match')
    coefficients=dict(terms)
    require(len(coefficients)==len(terms) and all(
        coefficients.get(m[:3]+(m[4],m[3],m[5]))==z for m,z in terms), 'The full section is symmetric in d,e')
    q = sum((k*product(x**e for x,e in zip((a,b,c,d,d,f),powers,strict=True))
             for powers,k in terms), ZERO)
    s,p = b+c,b*c
    D = d+1
    fd=d*d-(1+b)*(1+c)
    fn=(1+s)*D**2+(2*d+1)*p
    L=fn-f*fd
    R=(1+a)*((1-b)*(1-c)+(1-a)*(s-2*p))
    R+=d*(4+4*a-2*a*(a+1)*s+2*(a*a-1)*p)
    R+=d*d*(6+5*a-a*(a+1)*s-p)+(4+2*a)*d**3+d**4
    R+=f*((1+a*a-a)*(D*D-p)+a*(2*D-s))
    require(not (q-L*R), 'The d=e section factors as L times R')
    degrees=size(R,5)
    positive_at_faces(substitute(R,(a,b,c,d,f),(1+a,1+b,1+c,ONE,ONE),degrees),degrees[:3])
    return axes,fd,fn


def verify():
    axes,fd,fn=verify_root()
    U,V,C=map(unpack, FACTORS)
    for factor in (U,V,C):
        ordered_sign(factor,False)
        ordered_sign(factor,True)
    K=(1+a*b+a*c+b*c)*fd+(1-a)*fn
    P=(a*b*c+(1+d)**2)*fd+fn
    x=(a,b,c,d,d,f)
    g=[exceptional_value(PERMS[j],1)+sum(v for v,i in zip(x,axes,strict=True)
       if {PERMS[j][r] for r in BLOCKS[i][0]}==set(BLOCKS[i][1])) for j in BASIS]
    Jp=hessian([ONE]*14)
    J=[[int(x.terms.get(0,0)) for x in row] for row in Jp]
    Hg=hessian(g)
    require(not any(apply(J,[1]*14)), 'The constant coordinate is height neutral')
    require(not (bilinear(Jp,g,g)-2*(1+a*b+a*c+b*c+(1-a)*f)), 'Exact quadratic height invariant')
    require(not (bilinear(Hg,g,g)-6*(a*b*c+(1+d)**2+f)), 'Exact cubic height invariant')
    H=[[height*j-k for j,k in zip(r,s,strict=True)] for r,s in zip(J,Hg,strict=True)]

    # Check the explicit vector in the kernel of both H(h) and the height shift.
    u0=d*(1+d+c)
    u2=-(1+b)*(1+d+c)
    u4=d*(c-b)
    u=[ZERO,ZERO,u2,ZERO,u4,ZERO,ZERO,u2-u0,-u0,u4-u0,fd,u0-u4,ZERO,u0]
    require(not any(apply(J,u)), 'The explicit vector is height neutral')
    require(not any(substitute(p,(*X[:4],fn,P),(ONE,ONE,ONE,ONE,fd,K),(3,3,3,4,1,1))
                    for p in apply(H,u)), 'The explicit vector is in the Hessian kernel')
    Hf=[[z.derivative(4) for z in row] for row in Hg]
    require(not (bilinear(Hf,u,u)+2*fd**2), 'Strictly negative crossed derivative on the neutral vector')

    # Use the elementary height pivot and its eight neutral directions in coordinates 0 to 11.
    core=(0,2,3,6)
    reduced,pivots=row_reduce([row[:12] for row in J])
    require(tuple(pivots)==core, 'The height pivot must have rank four')
    basis=[[int(i==j) for i in range(14)] for j in core]
    for k in range(12):
        if k not in core:
            v=[int(i==k) for i in range(14)]
            for i,j in enumerate(core):
                r=-reduced[i][k]
                require(r.denominator==1, 'The chosen neutral basis is integral')
                v[j]=int(r)
            require(not any(apply(J,v)), 'The eight extra columns are height neutral')
            basis.append(v)

    D12=determinant(congruence(H,basis))
    D13=determinant(congruence(H,basis+[[1]*14])).derivative(5)
    substitutions=(*X[:4],fn,P)
    denominators=(ONE,ONE,ONE,ONE,fd,K)
    scaled12 = substitute(D12,substitutions,denominators,(*size(D12,4),3,4))
    scaled13 = substitute(D13,substitutions,denominators,(*size(D13,4),3,2))
    base=d*d*(1+d+c)**2
    require(not (scaled12-base*fd*U*V**2), 'Exact positive twelve-dimensional determinant')
    require(not (scaled13+2*base*K*U*C), 'Exact negative derivative in the height direction')
    print('Verified the full row-2 d=e small-principal family, including both coefficient orders.')


if __name__=='__main__':
    verify()
