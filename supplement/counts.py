"""Prescribing long cycle counts. Run with Python 3.10+ and assertions on."""
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from shifted import make


def schedule(counts, star=False, extra=0):
    """Return the length of the chain and its new chords, indexed from zero."""
    k = len(counts) - 1
    if k < 1 or counts[0] < 1 or any(type(c) is not int or c < 0 for c in counts):
        raise ValueError("Specify a positive first count and nonnegative later counts")
    if type(extra) is not int or extra < 0:
        raise ValueError("Extra order must be a nonnegative integer")
    if star:
        if max(counts) > 1:
            raise ValueError("Star requires a binary profile")
        return k+2+extra, [(0, j+1) for j in range(1, k+1) if counts[j]]
    losses = [j for j, c in enumerate(counts) for _ in range(c)][1:]
    if not losses:
        return k+1+extra, []
    pairs = []
    for i, d in enumerate(losses, 1):
        x = 3 + i*(k+1)
        y = x+d+1
        pairs += [(0, x-1), (1, y-1)]
    return 3+(len(losses)+1)*(k+1)+extra, pairs


def construct(counts, star=False, extra=0):
    """Build a whole graph and return its adjacency sets."""
    r = len(counts)
    m, pairs = schedule(counts, star, extra)
    g, blocks, _, _ = make(r, m-r, 'gap')
    # Block 1 starts u,0,1,2, the 23 ports,3,4, then the 45 ports.
    start = 6 + max(1, r-2)
    ports = blocks[1][start:start+m]
    assert len(ports) == m and all(3 % (r+1) in g[x] for x in ports)
    for a, b in pairs:
        x, y = ports[a], ports[b]
        assert x != y and x not in g[y]
        g[x].add(y)
        g[y].add(x)
    assert len(g) == max(45, (r+1)*(3*r+8)) + m-r
    assert min(map(len, g)) == 3
    return g


def path_counts(m, pairs, k):
    """Enumerate simple paths directly, without assuming their form."""
    g = [set() for _ in range(m)]
    for a, b in list(zip(range(m-1), range(1, m))) + pairs:
        g[a].add(b)
        g[b].add(a)
    stack = [(0, {0})]
    out = Counter()
    while stack:
        v, visited = stack.pop()
        if v == m-1:
            out[m-len(visited)] += 1
        else:
            stack.extend((w, visited | {w}) for w in g[v] - visited)
    return tuple(out[j] for j in range(k+1))


def cycle_counts(adj, k):
    """Count undirected cycles by loss from just a simple adjacency list.

    Select forward edges at each vertex exactly once. Partial solutions
    consist of disjoint paths. Pair their ends and mark saturated future
    vertices by -1. A cycle may close only when it is the sole component.
    Every edge still undecided is then necessarily absent.
    """
    n = len(adj)
    # Delay high-degree vertices to limit the number of future neighbours.
    def key(x):
        if len(adj[x]) <= 4:
            return x, 0
        return max((y for y in adj[x] if len(adj[y]) <= 4), default=n), 1
    order = sorted(range(n), key=key)
    index = {x:i for i, x in enumerate(order)}
    out = [0]*(k+1)
    cur = {((), 0):1}
    for v, old in enumerate(order):
        nxt = defaultdict(int)
        ahead = [index[z] for z in adj[old] if index[z] > v]
        for (state, lost), mult in cur.items():
            m = dict(state)
            if m.get(v) == -1:
                del m[v]
                nxt[tuple(sorted(m.items())), lost] += mult
                continue
            free = [x for x in ahead if m.get(x) != -1]
            if v in m:
                pairs = ((v, x) for x in free)
            else:
                if lost < k:
                    nxt[state, lost+1] += mult
                pairs = combinations(free, 2)
            for x, y in pairs:
                if m.get(x) == y:
                    if sum(z != -1 for z in m.values()) == 2:
                        # Every listed vertex after v is in the closed cycle.
                        loss = lost + n - v - 1 - sum(z > v for z in m)
                        if loss <= k:
                            assert loss >= 0
                            out[loss] += mult
                    continue
                a, b = m.get(x, x), m.get(y, y)
                q = m.copy()
                q[x] = q[y] = -1
                q[a], q[b] = b, a
                q.pop(v, None)
                nxt[tuple(sorted(q.items())), lost] += mult
        cur = nxt
    return tuple(out)


def verify():
    cases = 0
    for k in range(1, 9):
        for rest in product(range(2), repeat=k):
            c = (1,) + rest
            for extra in (0, 1):
                assert path_counts(*schedule(c, True, extra), k) == c
                cases += 1
        for size in range(5):
            for losses in combinations_with_replacement(range(k+1), size):
                c = tuple(losses.count(j) + int(j == 0) for j in range(k+1))
                for extra in (0, 1):
                    assert path_counts(*schedule(c, False, extra), k) == c
                    cases += 1
    print("Chain tests", cases)
    graphs = 0
    for k in range(1, 4):
        for star in (True, False):
            for first in ((1,) if star else (1, 2)):
                for rest in product(range(2 if star else 3), repeat=k):
                    c = (first,) + rest
                    g = construct(c, star)
                    observed = cycle_counts(g, k)
                    assert observed == c, (c, observed)
                    graphs += 1
        print("Checked both constructions through K =", k)
    for c in [(3, 0, 5, 1, 0, 4), (1, 2, 0, 0, 7), (2, 0, 1, 0, 3)]:
        for extra in (0, 1):
            g = construct(c, extra=extra)
            observed = cycle_counts(g, len(c)-1)
            assert observed == c, (c, observed)
            print("n =", len(g), "counts", observed)
            graphs += 1
    print("Whole-graph tests", graphs)


if __name__ == '__main__':
    verify()
