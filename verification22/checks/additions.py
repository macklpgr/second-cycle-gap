"""Expand the insertion proof, including connectedness of the resulting cycles."""
from collections import defaultdict

from graphs import edge, make, sizes


def verify(s, padded):
    t = s+1
    lengths = sizes(s)
    if padded:
        # Keep the chosen block intact. Change both parameters elsewhere.
        lengths[1:] = [(a+i, b+1) for i, (a, b) in enumerate(lengths[1:], 1)]
    n, edges, _, _, blocks = make(s, lengths)
    edges = set(edges)
    first = blocks[0]
    q = [b.q for b in blocks]
    tested = set()

    def traversal(i, kind):
        a, b, c = q[i], q[(i+1) % t], q[(i+2) % t]
        end = blocks[i].old[8]
        if kind == "00":
            return list(range(a, end+1)) + [b]
        assert kind in ("01", "11")
        return [a if kind == "01" else b] + list(range(a+1, end)) + [c]

    def test(target, initial, kinds, loss):
        added = edge(1, target)
        assert target not in tested and added not in edges
        adj = defaultdict(list)
        outside = []
        for path in [initial] + [traversal(i, kinds.get(i, "00")) for i in range(1, t)]:
            for x, y in zip(path, path[1:]):
                adj[x].append(y)
                adj[y].append(x)
                if edge(x, y) not in edges:
                    outside.append(edge(x, y))
        assert outside == [added]
        assert n-len(adj) == loss < s
        assert all(len(set(row)) == len(row) == 2 for row in adj.values())
        todo, reached = [0], {0}
        while todo:
            for x in adj[todo.pop()]:
                if x not in reached:
                    todo.append(x)
                    reached.add(x)
        assert len(reached) == len(adj)
        tested.add(target)

    for word, loss in [("12345678", 1), ("2345678", 2), ("321065478", 0),
                       ("45210678", s-1), ("543210678", 0), ("60125478", s-1),
                       ("745601238", s-1)]:
        run = first.expand(word)
        test(run[0], [0, 1] + run + [q[1]], {}, loss)
    for mark, word in [("23", "345210678"), ("45", "560123478"), ("78", "745601238")]:
        run = first.ports[mark]
        if mark == "78":
            run = run[::-1]
        for j, y in enumerate(run):
            test(y, [0, 1] + run[j:] + first.expand(word) + [q[1]], {}, j)
    via_eight = [0, 1] + first.expand("832106547") + first.ports["78"] + [q[2]]
    test(first.old[8], via_eight, {i: "11" if i == 2 else "01" for i in range(2, t)}, s-1)
    for d in range(2, t):
        test(q[d], [q[d]] + list(range(1, q[1]+1)), dict.fromkeys(range(d-1, t-1), "01"), t-d)
    assert tested == set(range(3, q[1])) | set(q[2:])
    return len(tested)
