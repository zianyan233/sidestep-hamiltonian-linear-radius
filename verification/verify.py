"""Pure integer, exhaustive finite checks. The unbounded proof is in Linear.lean."""
from functools import lru_cache
from itertools import combinations, permutations
from collections import Counter
import json

@lru_cache(None)
def pairs(n):
    return tuple(combinations(range(n), 2))

def edge(i, j):
    return (i, j) if i < j else (j, i)

def slots(p):
    return [edge(p[i-1], p[i]) for i in range(len(p))]

def gap_order(n, H):
    # Exact optimum, not a greedy path cover. Anchor 0 and retain one orientation.
    return min((sum(e not in H for e in slots((0,) + p)), (0,) + p)
               for p in permutations(range(1, n)) if p[0] < p[-1])

def join(n, H, k):
    return H | {e for e in pairs(n + k) if e[1] >= n}

def edits(N, d):
    for count in range(d+1):
        yield from combinations(pairs(N), count)

def repair(p, k, F, delta):
    # Construct an explicit cycle, with both passes independent of the NO checker.
    n = len(p)
    B = {v for e in delta for v in e}
    pristine = [u for u in range(n,n+k) if u not in B]
    c = []
    for i,x in enumerate(p):
        if edge(p[i-1],x) not in F:
            c.append(pristine.pop())
        c.append(x)
    for u in pristine:
        c.insert(0,u)
    for u in range(n,n+k):
        if u in B:
            j = next(i for i in range(len(c)) if c[i-1] not in B and c[i] not in B)
            c.insert(j,u)
    return c

def is_hamiltonian(N, F):
    # Independent exact subset DP over all paths beginning with 0.
    nbr = [0]*N
    for u,v in F:
        nbr[u] |= 1 << v
        nbr[v] |= 1 << u
    if any(row.bit_count() < 2 for row in nbr):
        return False
    ends = {1:1}
    for _ in range(N-1):
        nxt = {}
        for S, mask in ends.items():
            while mask:
                bit = mask & -mask
                mask ^= bit
                free = nbr[bit.bit_length()-1] & ~S
                while free:
                    t = free & -free
                    free ^= t
                    nxt[S|t] = nxt.get(S|t,0) | t
        ends = nxt
        if not ends:
            return False
    return bool(ends[(1 << N)-1] & nbr[0])

def one(n, H, d, counts, test_no=True):
    assert n > 4*d
    t, p = gap_order(n,H)
    counts['graphs'] += 1
    # Exactly the published k, including the extra one.
    k = t + 4*d + 1
    N = n + k
    J = join(n,H,k)
    for delta in edits(N, d):
        F = J.symmetric_difference(delta)
        c = repair(p,k,F,delta)
        assert sorted(c) == list(range(N)) and all(e in F for e in slots(c)), (H,delta,c)
        counts['yes_witnesses'] += 1
    # A different, smaller k tests the NO implication on every eligible size.
    if test_no:
        for k in range(t - 2*d):
            J = join(n,H,k)
            for delta in edits(n+k, d):
                assert not is_hamiltonian(n+k, J.symmetric_difference(delta)), (H,delta,k)
                counts['no_exact'] += 1

def main():
    first, second = Counter(), Counter()
    n = 5
    for mask in range(1 << len(pairs(n))):
        H = {e for j,e in enumerate(pairs(n)) if (mask >> j) & 1}
        one(n,H,1,first)
    n = 9
    for H in [set(slots(tuple(range(n)))), set(), {(0,j) for j in range(1,n)}]:
        one(n,H,2,second)
    print(json.dumps({'all_labeled_5_vertex_graphs_d1':dict(first),
                      'cycle_empty_star_9_vertices_d2':dict(second)},sort_keys=True))

if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Do not disable Python assertions')
    main()
