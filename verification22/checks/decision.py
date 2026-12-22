"""Independent Z3 decision test for a cycle with at most k omissions."""
import z3 as z

z.set_param("parallel.enable", False)
z.set_param("sat.threads", 1)


def decide(n, edges, k, exclude):
    assert 0 <= k <= n-3
    solver = z.SolverFor("QF_FD")
    solver.set(random_seed=12)
    pick = [z.Bool(f"e{i}") for i in range(len(edges))]
    omit = [z.Bool(f"o{v}") for v in range(n)]
    inc = [[] for _ in range(n)]
    for bit, (x, y) in zip(pick, edges):
        inc[x].append((bit, 1))
        inc[y].append((bit, 1))
    for v in range(n):
        solver.add(z.PbEq(inc[v] + [(omit[v], 2)], 2))
    solver.add(z.AtMost(*omit, k))
    if exclude:
        # C has the numerical order. Any other cycle uses a chord.
        assert sum(y-x in (1, n-1) for x, y in edges) == n
        solver.add(z.Or([b for b, (x, y) in zip(pick, edges) if y-x not in (1, n-1)]))

    while True:
        status = solver.check()
        if status == z.unsat:
            return None
        if status != z.sat:
            raise RuntimeError(solver.reason_unknown())
        model = solver.model()
        adj = [[] for _ in range(n)]
        for i, (x, y) in enumerate(edges):
            if z.is_true(model.eval(pick[i])):
                adj[x].append((y, i))
                adj[y].append((x, i))
        unseen = {v for v in range(n) if adj[v]}
        assert len(unseen) >= n-k and all(len(adj[v]) == 2 for v in unseen)
        while unseen:
            v = min(unseen)
            walk, used = [], []
            while v in unseen:
                walk.append(v)
                unseen.remove(v)
                v, i = next((w, j) for w, j in adj[v] if not used or j != used[-1])
                used.append(i)
            assert v == walk[0]
            if len(walk) >= n-k:
                return walk + walk[:1]
            # A longer simple cycle cannot contain this entire component.
            solver.add(z.Or([~pick[i] for i in used]))
            if len(walk) > k:
                # Both shores are too large to omit, so two crossings are necessary.
                side = set(walk)
                cut = [p for p, (x, y) in zip(pick, edges) if (x in side) != (y in side)]
                solver.add(z.AtLeast(*cut, 2) if len(cut) >= 2 else z.BoolVal(False))


def replacements(s):
    """Find one competing cycle for each possible new neighbour of global label 1."""
    from pathlib import Path
    file = Path(__file__).resolve().parents[1] / "graphs" / f"gap-{s}.edges"
    lines = file.read_text(encoding="ascii").splitlines()
    n, m = map(int, lines[0].split())
    edges = [tuple(map(int, line.split())) for line in lines[1:]]
    assert len(edges) == len(set(edges)) == m and (0, 1) in edges
    for v in range(2, n):
        if (1, v) in edges:
            continue
        w = decide(n, edges + [(1, v)], s-1, True)
        assert w and w[0] == w[-1] and n-s < len(w)-1 == len(set(w)) <= n
        assert set(w) <= set(range(n))
        used = {tuple(sorted(pair)) for pair in zip(w, w[1:])}
        assert used - set(edges) == {(1, v)}
        print(1, v, *w)


if __name__ == "__main__":
    import argparse
    if not __debug__:
        raise SystemExit("Enable assertions")
    parser = argparse.ArgumentParser(description="Regenerate insertion witnesses")
    parser.add_argument("gap", type=int, choices=(2, 3, 4))
    replacements(parser.parse_args().gap)
