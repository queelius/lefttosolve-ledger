"""Exact checks for allpowers.md with finite continuants and weighted returns."""
from math import comb
from flint import fmpz_poly, fmpq_poly, fmpq_mat, fmpq


def moments(n: int) -> fmpz_poly:
    """Return matrix coefficients by enumerating heights, not bridges."""
    height = {0: 1}
    values = [1]
    for k in range(1, 2*n+1):
        height = {
            i: height.get(i-1, 0) - height.get(i+1, 0) + 4*i*height.get(i, 0)
            for i in range(-k, k+1)
        }
        if k % 2 == 0:
            values.append(height[0])
        elif height[0]:
            raise ArithmeticError(k)
    return fmpz_poly(values)


def compare_continuants(r: fmpz_poly, n: int) -> None:
    v = fmpz_poly([0, 1])
    p, q = fmpz_poly([0]), fmpz_poly([1])
    for j in range(n, 0, -1):
        p, q = v*q, (1-4*j*v)*q + v*p
    # B(1/v)=p/q to the needed order. Cross multiply R(v²)U(v²)=1.
    f = fmpz_poly([r[i//2] if i%2 == 0 else 0 for i in range(2*n+1)])
    den = q*q(-v)
    top = den + v*(p*q(-v) - p(-v)*q)
    if (f*top-den).truncate(2*n+1):
        raise ArithmeticError("continuants")
    for j in range(n+1):
        predicted = (-1)**j * comb(2*j, j) + 32*int(j in (2, 3))
        if (r[j]-predicted) % 64:
            raise ArithmeticError(j)


def residue(c: fmpq, modulus: int) -> int:
    return int(c.p) * pow(int(c.q), -1, modulus) % modulus


def check_pade(r: fmpq_poly, m: int) -> None:
    mat = fmpq_mat([[r[i+j] for j in range(m)] for i in range(m)])
    col = mat.solve(fmpq_mat([[-r[i+m]] for i in range(m)]))
    b = fmpq_poly([1]+[col[i, 0] for i in reversed(range(m))])
    a = (b*r).truncate(m)
    rem = b*r-a
    L, J = rem[2*m], rem[2*m+1]
    if rem.truncate(2*m) or b.degree() != m or a.gcd(b).degree() != 0:
        raise ArithmeticError(m)
    if any(int(c.q)%2 == 0 for c in a.coeffs()+b.coeffs()):
        raise ArithmeticError((m, b))
    if (residue(L, 4), residue(b[m], 4), residue(a[m-1], 2),
        residue(J+(b[1]+2)*L, 64)) != (2, 2, m%2, 32*(m%2)):
        raise ArithmeticError((m, L, J))

    s = r*r
    ms = fmpq_mat([[s[i+j] for j in range(m+1)] for i in range(m+1)]).inv()

    def reverse_solve(t: fmpq_poly) -> fmpq_poly:
        v = ms * fmpq_mat([[t[m+i]] for i in range(m+1)])
        return fmpq_poly([v[i, 0] for i in reversed(range(m+1))])

    z = fmpq_poly([0, 1])
    G = reverse_solve(z**(2*m))
    G = G / G[0]
    P = (G*s).truncate(m)
    if (G*s-P).truncate(2*m):
        raise ArithmeticError(m)
    for j in range(max(m-2, 0), m):
        D = z**j
        g = reverse_solve(-D*r)
        f = (D*r+g*s).truncate(m)
        if ((D*r+g*s-f).truncate(2*m+1)
                or f*G-g*P != (D*G*r).truncate(2*m)):
            raise ArithmeticError((m, j))


if __name__ == "__main__":
    n = 120
    values = moments(n)
    compare_continuants(values, n)
    series = fmpq_poly(values)
    for degree in range(1, 17):
        check_pade(series, degree)
    print("Exact moments and congruences through 120, rational identities through degree 16 passed")
