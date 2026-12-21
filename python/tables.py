"""Matching transitions used by the schedule and its independent tests."""

if not __debug__:
    raise RuntimeError("Assertions must be enabled for this compiler.")


def pairs(size):
    return [(a, a + 1) for a in range(0, size, 2)]


def signal(i, b):
    return [(i + k, i + (k + 1 + 2 * b) % 6) for k in (0, 2, 4)]


def normal(edges):
    return sorted(tuple(sorted(e)) for e in edges)


def matching(edges, size):
    assert sorted(v for e in edges for v in e) == list(range(size))


def step(w, cmd):
    a, b = cmd
    assert 0 not in cmd and a != b and tuple(sorted(cmd)) in normal(w)
    d = next(u + v for u, v in w if 0 in (u, v))
    out = [(0, a), (d, b)] + [e for e in w if 0 not in e and a not in e]
    matching(out, 2 * len(w))
    return out


def run(size, word):
    history = [pairs(size)]
    for cmd in word:
        history.append(step(history[-1], cmd))
    return history


def rows(size, before, center, after):
    old, new = run(size, before), run(size, after)
    assert normal(step(old[-1], center)) == normal(new[-1])
    return old, new, step(old[-1], center[::-1])


def check(rows_, passes, left, right):
    old, new, third = rows_
    for history, wanted in [(old, left), (new, right)]:
        assert passes(history[-1]) == wanted
        if wanted:
            assert all(map(passes, history))
    assert passes(third) == (left ^ right)
