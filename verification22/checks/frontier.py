"""Exact undirected cycle counts by loss. Only n, the edge set and the budget matter."""
from collections import Counter
from itertools import combinations


def count(n, edges, limit):
    degree = Counter(x for e in edges for x in e)
    # Postponing high-degree vertices keeps these examples small.
    order = sorted(range(n), key=lambda v: degree[v] > 5)
    rank = {v: i for i, v in enumerate(order)}
    forward = [[] for _ in order]
    for x, y in edges:
        if rank[x] > rank[y]:
            x, y = y, x
        forward[x].append(y)

    # Absent = untouched. A self-pair is saturated. Other pairs are path ends.
    states = Counter({(0, ()): 1})
    answer = [0] * (limit+1)
    for step, v in enumerate(order):
        nxt = Counter()
        for (loss, state), ways in states.items():
            ends = dict(state)
            d = 0 if v not in ends else (2 if ends[v] == v else 1)
            if d == 0 and loss < limit:
                nxt[loss+1, state] += ways
            free = [w for w in forward[v] if ends.get(w) != w]
            for chosen in combinations(free, 2-d):
                after = ends.copy()
                closed = False
                for w in chosen:
                    if after.get(v) == w:
                        after[v], after[w] = v, w
                        closed = True  # necessarily the last incident edge
                    else:
                        # Join two paths, treating a fresh vertex as a singleton.
                        x, y = after.get(v, v), after.get(w, w)
                        after[v], after[w] = v, w
                        after[x], after[y] = y, x
                assert after[v] == v
                del after[v]
                if not closed:
                    nxt[loss, tuple(sorted(after.items()))] += ways
                elif all(x == y for x, y in after.items()):
                    # No other path survives. Untouched vertices must be absent.
                    total = loss + n - step - 1 - len(after)
                    if total <= limit:
                        answer[total] += ways
        states = nxt
    return answer
