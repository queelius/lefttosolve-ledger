"""Verify rational solvability of the systems in pairs.md by integer reduction."""
from dataclasses import dataclass
from math import comb

# For the one extra row the order is 3. Otherwise the order is twice the degree.
@dataclass(frozen=True)
class System:
    degree: int
    order: int
    cancel_tail: bool = False


def phase(n: int, mod: int) -> list[int]:
    """F(sqrt(z)) through degree n via B(X)=1/(X-4+B(X-4))."""
    b, shifted = [0,1],[0,1]
    for k in range(2,2*n):
        b.append((4*b[k-1]-sum(b[i]*shifted[k-1-i] for i in range(1,k-1)))%mod)
        shifted.append(sum(b[i]*comb(k-1,i-1)*pow(4,k-i,mod) for i in range(1,k+1))%mod)
    return [1]+[2*b[i]%mod for i in range(1,2*n,2)]


def system(case: System, f: list[int], mod: int) -> list[list[int]]:
    m, k = case.degree, case.order
    g = [sum(f[j]*f[i-j] for j in range(i+1))%mod for i in range(m+k)]
    # Unknowns in order A_0..A_{m-1}, B_0..B_{m-1}, C_0..C_m, D_0..D_{m-1}.
    def coefficients(seq: list[int], i: int) -> list[int]:
        return [seq[i-j] if j<=i else 0 for j in range(m)]

    def basis(i: int) -> list[int]:
        return [int(i==j) for j in range(m+1)]

    rows = [coefficients(g,i)+coefficients(f,i)+basis(i)+[0]*m for i in range(m+k)]
    for i in range(m+1):
        rows.append([0]*m+[2*x for x in coefficients(f,i)]+[4*x for x in basis(i)]
                    +coefficients(g,i))
    if case.cancel_tail:
        rows.append([0]*m+[30]+[0]*(m-1)+[64]+[0]*(2*m))
    return rows


def determinant(rows: list[list[int]], mod: int) -> int:
    """Exact Gaussian elimination with invertible pivots. Only the input copy is changed."""
    n = len(rows)
    if not all(len(row)==n for row in rows):
        raise ValueError(n)
    value = 1
    for j in range(n):
        pivot = next((i for i in range(j,n) if rows[i][j]%mod),None)
        if pivot is None:
            return 0
        if pivot!=j:
            rows[pivot], rows[j] = rows[j], rows[pivot]
            value = -value
        leading = rows[j][j]
        value = value*leading%mod
        inverse = pow(leading,-1,mod)
        tail = rows[j][j+1:]
        for i in range(j+1,n):
            c = rows[i][j]*inverse%mod
            if c:
                rows[i][j+1:] = [(a-c*b)%mod for a,b in zip(rows[i][j+1:],tail,strict=True)]
    return value


def main() -> None:
    mod, largest = 1_000_003, 32
    f = phase(3*largest,mod)
    if f[:6]!=[v%mod for v in (1,2,30,164,-18442,-1308964)]:
        raise ArithmeticError(f[:6])
    cases = [System(1,2),System(2,3,True)]
    cases.extend(System(m,2*m) for m in range(2,largest+1))
    for case in cases:
        rows = system(case,f,mod)
        value = determinant(rows,mod)
        if not value:
            raise ArithmeticError(case)
        print(case.degree,case.order,len(rows),value)


if __name__=="__main__":
    main()
