"""Exact checks of the integer-budget repair in AUDIT.md. No dependencies."""

from collections import Counter
from itertools import combinations, permutations
import json


def edge(x, y):
    return (x, y) if x < y else (y, x)


def slots(order):
    return {edge(order[i - 1], x) for i, x in enumerate(order)}


def connected(vertices, edges):
    if not vertices:
        return False
    seen = {min(vertices)}
    todo = list(seen)
    while todo:
        v = todo.pop()
        for x in vertices - seen:
            if edge(x, v) in edges:
                todo.append(x)
                seen.add(x)
    return seen == vertices


def solve(n, g, counts):
    """Return a graph and its cycle, or a graph and None if non-Hamiltonian."""
    q, vertices = n // 3, set(range(n))
    if n < 3 or not connected(vertices, g):
        counts["small_or_disconnected"] += 1
        return g, None
    p = [0]
    while True:
        outside = sorted(vertices - set(p))
        x = next((u for u in outside if edge(u, p[0]) in g), None)
        if x is not None:
            p.insert(0, x)
            continue
        y = next((u for u in outside if edge(p[-1], u) in g), None)
        if y is not None:
            p.append(y)
            continue

        h = len(p)
        assert h >= 3
        if len(outside) + 1 <= q:
            counts["completed"] += 1
            cycle = p + outside
            return g | slots(cycle), cycle

        left = {i for i in range(h - 1) if edge(p[0], p[i + 1]) in g}
        right = {i for i in range(h - 1) if edge(p[i], p[-1]) in g}
        if not left & right:
            counts["isolated"] += 1
            v = p[0] if len(left) <= len(right) else p[-1]
            incident = {e for e in g if v in e}
            assert len(incident) <= q
            return g - incident, None

        counts["extensions"] += 1
        i = min(left & right)
        cycle = p[:i + 1] + p[i + 1:][::-1]
        assert slots(cycle) <= g
        u, j = next((u, j) for u in outside for j, v in enumerate(cycle)
                    if edge(u, v) in g)
        p = [u] + cycle[j:] + cycle[:j]
        assert len(set(p)) == h + 1


def check_all(limit):
    """Directly check every output, enumerating all possible cycles for nil."""
    counts = Counter()
    for n in range(limit + 1):
        pairs = list(combinations(range(n), 2))
        valid = set(pairs)
        tours = [] if n < 3 else [
            slots((0,) + p) for p in permutations(range(1, n)) if p[0] < p[-1]]
        for mask in range(1 << len(pairs)):
            g = {e for i, e in enumerate(pairs) if (mask >> i) & 1}
            f, cycle = solve(n, g, counts)
            assert f <= valid and len(f ^ g) <= n // 3
            if cycle is None:
                assert not any(t <= f for t in tours)
            else:
                assert n >= 3 and sorted(cycle) == list(range(n)) and slots(cycle) <= f
            counts["graphs"] += 1
    assert counts["extensions"] and counts["isolated"] and counts["completed"]
    return dict(counts)


def min_additions(n, g):
    """Independent exact DP: minimum missing edges on a cyclic ordering."""
    costs = {(1, 0): 0}
    for _ in range(n - 1):
        nxt = {}
        for (seen, v), cost in costs.items():
            for u in range(1, n):
                if not (seen >> u) & 1:
                    key = (seen | (1 << u), u)
                    nxt[key] = min(nxt.get(key, n), cost + (edge(u, v) not in g))
        costs = nxt
    return min(cost + (edge(v, 0) not in g) for (_, v), cost in costs.items())


def check_family(limit):
    rows = []
    for q in range(1, limit + 1):
        for r in [1, 2]:
            n = 3 * q + r
            h = n - q
            g = {(i, i + 1) for i in range(h - 1)} | {(1, u) for u in range(h, n)}
            assert connected(set(range(n)), g) and 3 * (n - h) < n
            assert all(edge(i, u) not in g for i in [0, h - 1] for u in range(h, n))
            optimum = min_additions(n, g)
            assert optimum == q + 1 > n // 3
            rows.append({"N": n, "budget": q, "min_additions": optimum})
    return rows


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Do not disable Python assertions")
    print(json.dumps({"all_labeled_through_6": check_all(6),
                      "path_with_leaves": check_family(4)}, sort_keys=True))
