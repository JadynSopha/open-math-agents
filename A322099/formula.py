from fractions import Fraction
from collections import defaultdict


def match():
    """Directed matching on 84 indices from @jaykobdetar's A322099 note."""
    data = (
        (30, (30, 15, 10, -5)),
        (41, (40, 35, 14, -8)),
        (31, (28, 21, -20, 15, -10)),
        (24, (20, 12, 6, 5, -2)),
        (11, (6, 3, -2)),
    )
    for c, ds in data:
        for d in ds:
            yield c - d, c + d
            yield 83 - c + d, 83 - c - d


M = list(match())


def cap():
    """Edges of the initial 1,050 paths in offset coordinates."""
    links = [(13, 9), (8, 14), (5, 17), (11, 7), (6, 12), (3, 15)]
    for a, b in M:
        for u, v in links:
            yield 84 * u + a, 84 * v + a
            yield 84 * v + b, 84 * u + b
        for i in range(35):
            if 25 <= i < 30 or i in [3, 11, 12, 13, 14, 15, 17]:
                continue
            if i in [5, 6, 8] or (i not in [7, 9] and i % 5 in (0, 2, 4)):
                yield 84 * i + b, 84 * i + a
            else:
                yield 84 * i + a, 84 * i + b


def strip():
    """One eight-row extension. The orientation is fixed by the cap."""
    for a, b in M:
        for j in range(5):
            for u, v in [
                (0, 12),
                (3, 9),
                (4, 8),
                (7, 5),
                (2, 14),
                (5, 11),
                (6, 10),
                (9, 7),
            ]:
                if j in (1, 3):
                    u, v = v, u
                yield 420 * u + 84 * j + a, 420 * v + 84 * j + a
                yield 420 * v + 84 * j + b, 420 * u + 84 * j + b


def neutral(e):
    """Each midpoint must have zero total reciprocal signed difference."""
    d = defaultdict(Fraction)
    for x, y in e:
        d[x + y] += Fraction(1, y - x)
    assert not any(d.values())


def paths(e):
    """Reject duplicate slots and cycles, then return each chain keyed by its start."""
    e = list(e)
    f = dict(e)
    S = set(f)
    T = set(f.values())
    assert len(e) == len(f) == len(T)
    result = {}
    vis = set()
    for a in sorted(S - T):
        p = [a]
        while p[-1] in f:
            p.append(f[p[-1]])
            assert len(p) <= len(e) + 1
        assert not vis.intersection(p)
        vis.update(p)
        result[a] = p
    assert vis == S | T
    return result


def network(t):
    return paths(
        list(cap())
        + [(u + 3360 * k, v + 3360 * k) for k in range(2 * t) for u, v in strip()]
    )
