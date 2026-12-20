"""Check the half-integer and integer scales directly as polynomials in 1/x."""
from dataclasses import dataclass
from flint import fmpq, fmpq_mat, fmpq_poly
from allpowers import moments

Z = fmpq_poly([0, 1])


@dataclass(frozen=True)
class Approximant:
    a: fmpq_poly
    b: fmpq_poly
    leading: fmpq
    second: fmpq


def pade(r: fmpq_poly, j: int) -> Approximant:
    # Solve for a from a*U = b to order 2j rather than b from b*R = a.
    u = reciprocal(r, 2*j+2)
    mat = fmpq_mat([[u[n-i] for i in range(1, j)] for n in range(j+1, 2*j)])
    col = mat.solve(fmpq_mat([[-u[n]] for n in range(j+1, 2*j)]))
    a = fmpq_poly([1]+[col[i, 0] for i in range(j-1)])
    b = (a*u).truncate(j+1)
    remainder = b*r-a
    if remainder.truncate(2*j):
        raise ArithmeticError(j)
    return Approximant(a, b, remainder[2*j], remainder[2*j+1])


def reciprocal(p: fmpq_poly, n: int) -> fmpq_poly:
    inverse = fmpq_poly([1/p[0]])
    order = 1
    while order < n:
        order *= 2
        inverse = (inverse*(2-p*inverse)).truncate(order)
    return inverse.truncate(n)


def check_pair(r: fmpq_poly, m: int) -> None:
    d, e = pade(r, m), pade(r, m+1)
    if e.a*d.b-d.a*e.b != d.leading*Z**(2*m):
        raise ArithmeticError(("determinant", m))
    # Evaluate the exact expression for V_j/p with T=R(z)/R(w).
    # z=t^2, w=t^(2m+1)/s. The scale s need not be an integer.
    for s in (fmpq(1), fmpq(5, 7)):
        w = Z**(2*m+1)/s
        tmax = 4*m+5
        t = (r.truncate(tmax//2+1)(Z**2)
             *reciprocal(r.truncate(4)(w), tmax)).truncate(tmax)
        targets = [
            (-d.leading*s, -d.second*s-30/s),
            (-30/s, -e.leading*s-30*(e.b[1]-2)/s)
        ]
        for j, ap, (constant, quad) in zip((m, m+1), (d, e), targets, strict=True):
            diff = s*((1+2*w)*ap.a(Z**2)-ap.b(Z**2)*t)
            shift = 2*m+2*j
            if diff.truncate(shift+3) != Z**shift*(constant+quad*Z**2):
                raise ArithmeticError(("half", m, j, s))

    if m >= 3 and m % 2:
        # Expand k^2 by the opposite formal quotient, (bR-a)/a.
        raw = ((d.b*r-d.a)*reciprocal(d.a, 2*m+3)).truncate(2*m+3)
        phase = fmpq_poly([raw[2*m+i] for i in range(3)])
        series = (-30*reciprocal(phase*d.b*d.b, 3)).truncate(3)
        if (series[0]*d.leading != -30 or series[1] == 0
                or series[1]/series[0] != -2-d.b[1]-d.second/d.leading):
            raise ArithmeticError(("integer", m))
        result = (series[0]+series[1]*Z)*d.b*d.b
        if result.degree() != 2*m+1:
            raise ArithmeticError(("last power", m))


if __name__ == "__main__":
    series = fmpq_poly(moments(52))
    for degree in range(1, 17):
        check_pair(series, degree)
    print("Two half-integer tests per degree, odd obstructions and consecutive determinants through 16 passed")
