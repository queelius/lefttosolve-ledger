"""Choose an order on the directed cycle gaps, up to all factor symmetries."""

from itertools import permutations, product

from factor import Encoding


def gaps(g: Encoding) -> None:
    """Compare the 2-cycle incidences at every gap to equivalent labelings.

    Each pair of bits is (small -> next vertex, preceding vertex -> small).
    Prioritise pairs in different 2-cycles. Reversing all arcs and reflecting
    the large cycle turns each gap into a reflected gap with the two bits swapped.
    """
    *pairs, large = g.cycles
    if len(large) < 3 or not all(len(b) == 2 for b in pairs):
        raise ValueError(g.sizes)

    def row(order, start, flip):
        for k in range(len(large)):
            i = (start - k if flip else start + k) % len(large)
            left, right = large[i], large[(i + 1) % len(large)]
            for x in order:
                a, b = g.var(x, right), g.var(left, x)
                yield from (b, a) if flip else (a, b)

    plain = list(row([v for a in zip(*pairs) for v in a], 0, False))
    for seq in permutations(pairs):
        for oriented in product(*[(p, p[::-1]) for p in seq]):
            order = [v for a in zip(*oriented) for v in a]
            for start, flip in product(range(len(large)), (False, True)):
                prior = ()
                for a, b in zip(plain[:32], row(order, start, flip)):
                    if a == b:
                        continue
                    g.add(*prior, a, -b)
                    same = g.new()
                    g.add(*prior, a, same)
                    g.add(*prior, -b, same)
                    prior = (-same,)
