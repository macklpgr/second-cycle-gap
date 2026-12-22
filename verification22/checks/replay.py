"""Read-only replay. The optional Z3 pass also checks every decision witness."""
import argparse
import csv
import random
from collections import Counter
from itertools import combinations
from pathlib import Path

import additions
import counts
import frontier
import graphs

BASE = Path(__file__).resolve().parents[1]
SAMPLES = {2: (45, 75, {3: 39, 4: 3, 7: 3}, 621, [2, 39]),
           3: (68, 116, {3: 60, 4: 4, 9: 4}, 9812, [2, 5, 57]),
           4: (100, 175, {3: 90, 4: 5, 12: 5}, 75025, [4, 7, 11, 74])}


def integers(row):
    return list(map(int, row.split()))


def cycle(n, edges, walk, limit):
    assert walk[0] == walk[-1]
    assert n >= len(walk)-1 == len(set(walk)) >= n-limit >= 3
    chosen = {tuple(sorted(pair)) for pair in zip(walk, walk[1:])}
    assert len(chosen) == len(walk)-1 and chosen <= set(edges)
    return chosen


def graph(s):
    name = BASE / "graphs" / f"gap-{s}"
    data = name.with_suffix(".edges").read_text(encoding="ascii")
    walks = name.with_suffix(".cycles").read_text(encoding="ascii")
    header, *rows = data.splitlines()
    n, m = integers(header)
    edges = [tuple(integers(row)) for row in rows]
    assert len(set(edges)) == len(edges) == m
    assert all(0 <= x < y < n for x, y in edges)
    C, D = map(integers, walks.splitlines())
    assert C == list(range(n)) + [0] and len(D) == n-s+1
    assert cycle(n, edges, C, 0) != cycle(n, edges, D, s)
    assert (data, walks) == graphs.encode(*graphs.make(s, graphs.sizes(s)))

    adj = [set() for _ in range(n)]
    for x, y in edges:
        adj[x].add(y)
        adj[y].add(x)
    hist = dict(sorted(Counter(map(len, adj)).items()))
    assert (n, m, hist) == SAMPLES[s][:3]
    tested = 0
    for pair in combinations(range(n), 2):
        unseen = set(range(n)) - set(pair)
        stack = [unseen.pop()]
        while stack:
            reached = adj[stack.pop()] & unseen
            unseen -= reached
            stack.extend(reached)
        assert not unseen
        tested += 1
    print(f"n={n} m={m} degrees={hist} connected after {tested} pairs of deletions")
    return n, edges


def insertions(s, n, edges):
    original = set(edges)
    todo = {(1, v) for v in range(2, n)} - original
    assert len(todo) == n-4 and (0, 1) in original
    losses = [0]*s
    for row in (BASE / "certificates" / f"add-{s}.txt").read_text(encoding="ascii").splitlines():
        x, y, *walk = integers(row)
        todo.remove((x, y))
        chosen = cycle(n, original | {(x, y)}, walk, s-1)
        assert chosen - original == {(x, y)}
        losses[n+1-len(walk)] += 1
    assert not todo and losses == SAMPLES[s][4]
    print(f"  all {sum(losses)} nonedges at label 1, witnesses by loss {losses}")


def decision_test(decide, n, edges, limit, expected, exclude=False):
    if decide is None:
        return
    w = decide(n, edges, limit, exclude)
    assert (w is not None) == expected
    if w is not None:
        chosen = cycle(n, edges, w, limit)
        assert not exclude or any(y-x not in (1, n-1) for x, y in chosen)


def operations(n, edges, decide):
    remaining = set(edges)
    summary = Counter()
    with (BASE / "certificates" / "operations.csv").open(encoding="ascii", newline="") as f:
        for row in csv.DictReader(f):
            u, v = int(row["u"]), int(row["v"])
            remaining.remove((u, v))
            on = v-u in (1, n-1)
            assert int(row["in_C"]) == int(on)
            deletion = [e for e in edges if e != (u, v)]
            labels = list(range(n))
            labels[v:] = [u] + list(range(v, n-1))
            contraction = sorted({tuple(sorted((labels[x], labels[y]))) for x, y in deletion})
            assert len(contraction) == int(row["contract_m"])
            assert all(0 <= x < y < n-1 for x, y in contraction)
            results = []
            for name, order, graph_edges in (("delete", n, deletion), ("contract", n-1, contraction)):
                total, = frontier.count(order, graph_edges, 0)
                assert total == int(row[name+"_count"])
                decision_test(decide, order, graph_edges, 0, total > 0)
                witness = integers(row[name+"_witness"])
                assert bool(witness) == (total > 0)
                if witness:
                    cycle(order, graph_edges, witness, 0)
                results.append(total)
            summary[(on, *results)] += 1
    assert not remaining and summary == {(True, 0, 1): 45, (False, 1, 0): 30}
    print("  Hamilton counts (delete, contract): 45 cycle edges (0,1), 30 chords (1,0)")


def regression(decide):
    rng = random.Random(20261222)
    for n in range(5, 10):
        for i in range(24):
            planted = i % 2 == 0
            edges = [(x, y) for x, y in combinations(range(n), 2)
                     if (planted and y-x in (1, n-1)) or rng.random() < (i % 7+1)/9]
            adj = [[] for _ in range(n)]
            for x, y in edges:
                adj[x].append(y)
                adj[y].append(x)
            exact = [0]*(n-2)

            def extend(path):
                for w in adj[path[-1]]:
                    if w == path[0] and len(path) >= 3 and path[1] < path[-1]:
                        exact[n-len(path)] += 1
                    if w > path[0] and w not in path:
                        extend(path+[w])

            for v in range(n):
                extend([v])
            assert frontier.count(n, edges, n-3) == exact
            for k in range(3):
                decision_test(decide, n, edges, k, sum(exact[:k+1]) > int(planted), planted)
    print("Direct cycle regression: 120 graphs of orders 5..9, seed 20261222")


def compare(s, pairs, tag, expected=None):
    n, edges, C, D, _ = graphs.make(s, pairs)
    assert len(edges) == n + sum(6+a+b+s-1 for a, b in pairs)
    assert min(Counter(x for e in edges for x in e).values()) == 3
    assert cycle(n, edges, C+[0], 0) != cycle(n, edges, D+[0], s)
    assert len(D) == n-s
    answer = frontier.count(n, edges, s)
    assert answer == [1] + [0]*(s-1) + [counts.formula(s, pairs)]
    assert expected is None or answer[-1] == expected
    print(f"  {tag} s={s} n={n} counts={answer}")


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sat", action="store_true", help="also run the independent Z3 decisions")
    decide = None
    if parser.parse_args().sat:
        from decision import decide, z
        print("Z3", z.get_version_string())
    regression(decide)
    counts.check()
    for s in SAMPLES:
        n, edges = graph(s)
        answer = frontier.count(n, edges, s)
        assert answer == [1] + [0]*(s-1) + [SAMPLES[s][3]]
        assert answer[-1] == counts.formula(s, graphs.sizes(s))
        print(f"  loss counts={answer}")
        for k in (s-1, s):
            decision_test(decide, n, edges, k, k == s, True)
        insertions(s, n, edges)
        if s == 2:
            operations(n, edges, decide)
    print("Other orders and padding conventions")
    for s, extra, expected in [(2, 1, 563), (2, 22, 563), (3, 1, 8706), (3, 31, 8706),
                               (4, 1, 75023), (4, 37, 75023), (5, 0, 900030),
                               (5, 1, 900028), (6, 0, 10500035)]:
        compare(s, graphs.sizes(s, extra), "23" if extra else "base", expected)
    for s in range(2, 6):
        compare(s, graphs.sizes(s, 2, "45"), "45", counts.formula(s, graphs.sizes(s))-1)
    for s in range(2, 5):
        compare(s, [(a+i % 2, b+i+1) for i, (a, b) in enumerate(graphs.sizes(s))], "mixed")
    number = sum(additions.verify(s, pad) for s in range(3, 17) for pad in (False, True))
    print(f"Insertion proof: {number} routes for s=3..16, base and padded")
    if decide is not None:
        print("Z3 agreed on 360 regression, 6 threshold and 150 operation decisions")
    print("All requested checks passed.")


if __name__ == "__main__":
    main()
