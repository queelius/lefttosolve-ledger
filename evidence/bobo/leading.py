"""Find both ends of the ten-billionth exceptional term without storing its middle."""

from dataclasses import dataclass


@dataclass(frozen=True)
class Digits:
    length: int
    first: int
    last: int


def ends(k: int, g: int, places: int = 100) -> Digits:
    if k < 0 or g <= 0 or g % 2 == 0 or places <= 0:
        raise ValueError((k, g, places))
    unit = 10**places
    modulus = 2 * unit
    quantum = 10**32
    ceiling = unit * quantum**2
    exponent = 0
    low = prev_low = high = prev_high = q = prev = 1
    for i in range(k):
        a = 4 * i + 6
        q, prev = (a * q + prev) % modulus, q
        low, prev_low = a * low + prev_low, low
        high, prev_high = a * high + prev_high, high
        if high >= ceiling:
            low //= quantum
            prev_low //= quantum
            high = -(-high // quantum)
            prev_high = -(-prev_high // quantum)
            exponent += 32
    if exponent == 0:
        left, right = (g * low + 1) // 2, (g * high + 1) // 2
    else:
        left, right = g * low // 2, g * high // 2 + 1
    small, big = str(left), str(right)
    if len(small) != len(big) or small[:places] != big[:places]:
        raise ArithmeticError(k)
    return Digits(len(small) + exponent, int(small[:places]), ((g * q + 1) // 2) % unit)


if __name__ == "__main__":
    if ends(76, 3, 30) != Digits(
        159, 193463598054124003075883525963, 65271448636825122329956528390
    ):
        raise ArithmeticError(101)
    print(ends(16_624_956, 1017))
