"""The smaller child. Terminal i is encoded by -i, position j by j."""

from ring_checks import pairs, physical, target

N = 34
TIPS = 11, 17
SITES = [28, 26, 22, 30, 8, 21, 4, 2, 14, 32, 19]
INTERNAL = [
    (1, 10),
    (3, 15),
    (5, 20),
    (6, 31),
    (7, 12),
    (9, 13),
    (16, 29),
    (18, 25),
    (23, 27),
    (24, 33),
]
READ = [5, 6, 3, 4, 1, 2]


def cells(k):
    wires = INTERNAL + [(-i, x) for i, x in enumerate(SITES, 1)]
    for i in range(k):
        first, t = N + 8 * i, 14 + 6 * i
        wires.append((first, first + 7))
        wires.extend((first + j, -(t + z - 1)) for j, z in enumerate(READ, 1))
    return wires


def insert(order, wires, phase, cycle):
    """Derive the printed table by permuting a list of terminals in one phase."""
    n = len(order)
    new = list(range(n, n + 2 + 2 * len(cycle)))
    cut = {-x: n + 2 + 2 * i for i, x in enumerate(cycle)}
    result = [(cut.get(a, a), cut.get(b, b)) for a, b in wires]
    result += [(new[0], new[-1])] + [(-x, n + 1 + 2 * i) for i, x in enumerate(cycle)]
    return (order + new[::-1] if phase else [0] + new + order[1:]), result


def check():
    assert __debug__
    contacts = [13, 8, 12, 6, 3, 11, 10, 5, 4, 2, 9]
    order, wires = list(range(14)), [(-i, j) for i, j in enumerate(contacts, 1)]
    for y, cyc in enumerate([[8, 7, 10, 5], [10, 4, 1, 2]]):
        order, wires = insert(order, wires, y, cyc)
    assert tuple(order.index(i) for i in (1, 7)) == TIPS

    def pos(i):
        return i if i < 0 else order.index(i)

    assert pairs((pos(i), pos(j)) for i, j in wires) == pairs(cells(0))
    for k in [0, 1, 2, 3, 10, 21]:
        # The straight continuation (12,13) is a subdivision of the return.
        # These two boundary names simplify the induction.
        M, holes = physical(list(range(N + 8 * k)), TIPS, cells(k) + [(-12, -13)], k)
        assert M == {b: target(b, k) for b in range(2)}
        assert len(holes) == N // 2 + 1 + 4 * k
        if not k:
            assert all(
                row == ([3, 2] if j == 12 else [2, 2]) for j, row in holes.items()
            )
            print("Base cycles for the two live exteriors", holes)
        print("verified", k, "extra reads,", len(holes), "holes, both exteriors")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use assertions")
    check()
