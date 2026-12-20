"""Check the prime-by-prime identity against direct primitive Gaussian products."""

from collections.abc import Iterator
from dataclasses import dataclass
from math import gcd, isqrt, lcm, log


@dataclass(frozen=True)
class Ratios:
    lcm_over_height: int
    height_over_kernel: int


def primes(limit: int) -> Iterator[int]:
    allowed = bytearray([1])*(limit+1)
    for p in range(2,isqrt(limit)+1):
        if allowed[p]:
            allowed[p*p::p] = bytes((limit-p*p)//p+1)
    yield from (p for p in range(2,limit+1) if allowed[p])


def root(p: int) -> int:
    for u in range(2,p):
        r = pow(u,(p-1)//4,p)
        if (r*r+1)%p == 0:
            return r
    raise ValueError(p)


def local(n: int) -> Ratios:
    """Primes above 2n cancel from both ratios."""
    first = 2**(1-(((n+1)//2)%2))
    second = 1
    for p in primes(2*n):
        if p%4 != 1:
            continue
        r, m = root(p), p
        power = diff = 0
        while m <= n*n+1:
            if min(r,m-r) > n:
                break
            power += 1
            diff += int(r <= n%m)-int(m-r <= n%m)
            if m*p > n*n+1:
                break
            r += m*(-((r*r+1)//m)*pow(2*r,-1,p)%p)
            m *= p
        h = abs(diff)
        first *= p**(power-h)
        second *= p**(h-h%2)
    return Ratios(first,second)


def direct(limit: int) -> Iterator[Ratios]:
    """No root counts. Factor the individual norms and track prime parity."""
    a, b, multiple, kernel = 1, 0, 1, 1
    for n in range(1,limit+1):
        a,b = a-n*b, b+n*a
        g = gcd(a,b)
        a, b = a//g, b//g
        w = n*n+1
        multiple = lcm(multiple,w)
        p = 2
        while p*p <= w:
            while w%p == 0:
                kernel = kernel//p if kernel%p == 0 else kernel*p
                w //= p
            p += 1
        if w>1:
            kernel = kernel//w if kernel%w == 0 else kernel*w
        height = a*a+b*b
        if multiple%height or height%kernel:
            raise ArithmeticError(n)
        yield Ratios(multiple//height,height//kernel)


if __name__=="__main__":
    for n, ratios in enumerate(direct(1024),1):
        if n<=256 or n%16 == 0:
            by_prime = local(n)
            if ratios != by_prime:
                raise ArithmeticError(n,ratios,by_prime)
    print("304 direct comparisons passed")
    for n in (1000,10000,100000):
        ratios = local(n)
        print(n,log(ratios.lcm_over_height)/n,log(ratios.height_over_kernel)/n)
