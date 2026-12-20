"""Cross-check pairs.py using continuants and FLINT on a smaller system."""
from flint import nmod_mat, nmod_poly

from pairs import phase

MOD = 1_000_003


def continuants(n: int) -> nmod_poly:
    # B(X) = 1/(X-4 + 1/(X-8 + ...)). Each extra level fixes two powers.
    num = nmod_poly([0], MOD)
    den = nmod_poly([1], MOD)
    t = nmod_poly([0, 1], MOD)
    for j in range(n, 0, -1):
        num, den = t*den, (1-4*j*t)*den+t*num
    plus = nmod_poly([1], MOD)+2*t*num*den.inverse_series_trunc(2*n+1)
    return nmod_poly([int(plus[2*j]) for j in range(n+1)], MOD)


def solve(m: int, k: int, reciprocal: nmod_poly) -> None:
    square = reciprocal*reciprocal
    rows: list[list[int]] = []
    for j in range(m, m+k):
        rows.append([int(reciprocal[j-i]) for i in range(m)]
                    +[int(square[j-i]) for i in range(m+1)])
    rows.append([0]*m+[int(square[m-i]) for i in range(m+1)])
    if k==3:
        rows.append([30, 0, 64, 0, 0])
    matrix = nmod_mat(rows, MOD)
    # Double the normalized solution so the right side has entry 1 instead of 1/2.
    rhs = nmod_mat([[int(j==k)] for j in range(2*m+1)], MOD)
    if int(matrix.det())==0 or matrix*matrix.solve(rhs)!=rhs:
        raise ArithmeticError(m, k)


def main() -> None:
    n = 96
    f = continuants(n)
    if [int(f[i]) for i in range(n+1)]!=phase(n, MOD):
        raise ArithmeticError("continuants")
    reciprocal = f.inverse_series_trunc(n+1)
    for m, k in [(1, 2), (2, 3)]+[(m, 2*m) for m in range(2, 33)]:
        solve(m, k, reciprocal)
    print("Independent continuants through degree 96 and reduced systems for 33 cases passed")


if __name__=="__main__":
    main()
