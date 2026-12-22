"""Core permutation test, direct path counts after subdivision and the ring formula."""
from collections import Counter, defaultdict
from itertools import permutations, product
from math import prod

MARKS = ("23", "45", "78")
CORE = {str(x)+str(x+1) for x in range(8)} | {"06", "14", "25", "38", "47"}


def routes(start, end, terminal=None):
    """Suppress all chains. The terminal one cannot be used as a step."""
    if start == end:
        return  # a singleton cannot meet the terminal loss budget
    pool = sorted(set("012345678") - {start, end})
    for k in range(len(pool)+1):
        for middle in permutations(pool, k):
            word = start + "".join(middle) + end
            steps = {min(x, y)+max(x, y) for x, y in zip(word, word[1:])}
            if steps <= CORE and terminal not in steps:
                missing = "".join(c for c, e in zip("abc", MARKS)
                                  if e != terminal and e not in steps)
                yield word, 9-len(word), missing


def table():
    ordinary = sorted(routes("0", "8"))
    grouped = defaultdict(list)
    for _, r, missing in ordinary:
        grouped[missing].append(r)
    assert {k: sorted(v) for k, v in grouped.items()} == {
        "": [0], "a": [2, 2, 3], "b": [0, 1, 2], "c": [1, 1, 2],
        "ab": [1, 2, 4, 5], "ac": [2, 3], "bc": [0, 1, 3, 4], "abc": [0, 1, 3, 4]}
    terminal = []
    for mark in MARKS:
        for end in mark:
            for start in "08":
                for word, r, missing in routes(start, end, mark):
                    if r + len(missing) <= int(start == "0"):
                        terminal.append((mark, end, start, word, r, missing))
    assert all((r + len(missing)) == int(start == "0")
               for _, _, start, _, r, missing in terminal)
    groups = Counter((h, x, m) for _, h, x, _, _, m in terminal)
    assert [[groups[h, x, m] for x, m in (("0", ""), ("0", "a"), ("0", "b"),
                                          ("0", "c"), ("8", ""))]
            for h in "234578"] == [
        [1, 0, 1, 0, 0], [2, 0, 1, 0, 1], [2, 1, 0, 0, 0],
        [2, 1, 0, 0, 2], [1, 0, 0, 0, 2], [2, 0, 1, 0, 0]]
    assert len(ordinary) == 24 and len(terminal) == 20
    return ordinary, sorted(terminal)


def factors(s, a, b):
    return 2 + int(b == s) + 2*(a == s-2), 10 + 2*(a == 1), 5


def formula(s, pairs):
    t = s+1
    assert len(pairs) == t and all(a >= max(1, s-2) and b >= s for a, b in pairs)
    local, port, span = zip(*(factors(s, a, b) for a, b in pairs))
    total = sum(local)
    for i in range(t):
        j = (i+1) % t
        total += (port[j]+span[j])*prod(port[h] for h in range(t) if h not in (i, j))
    return total


def expanded(s, a, b):
    """Walk the actual piece. Count even partial runs ending at individual ports."""
    adj = defaultdict(set)
    ports = set()
    for x, y in sorted(CORE):
        prev = x
        for k in range({"23": a, "45": b, "78": s-1}.get(x+y, 0)):
            p = (x, k)
            ports.add(p)
            adj[prev].add(p)
            adj[p].add(prev)
            prev = p
        adj[prev].add(y)
        adj[y].add(prev)

    def visit(v, seen):
        loss = len(adj)-len(seen)
        if start == "0" and v == "8" and loss <= s:
            counts["ordinary", loss] += 1
        if v in ports and loss <= int(start == "0"):
            counts[start, loss] += 1
        for w in adj[v] - seen:
            visit(w, seen | {w})

    counts = Counter()
    for start in "08":
        visit(start, {start})
    L, F, H = factors(s, a, b)
    assert counts == {("ordinary", 0): 1, ("ordinary", s): L, ("0", 1): F, ("8", 0): H}


def projections(t):
    """Check every type word without using the flow argument."""
    good = set()
    for row in product(("00", "01", "11"), repeat=t):
        if row.count("00") == 0:
            continue  # even the minimum possible loss exceeds t-1
        adj = [[] for _ in row]
        for i, (x, y) in enumerate(row):
            a, b = (i+int(x)) % t, (i+1+int(y)) % t
            adj[a].append(b)
            adj[b].append(a)
        if any(len(r) != 2 for r in adj):
            continue
        seen, stack = {0}, [0]
        while stack:
            for v in adj[stack.pop()]:
                if v not in seen:
                    stack.append(v)
                    seen.add(v)
        if len(seen) == t:
            good.add(row)
    base = ("00", "11") + ("01",)*(t-2)
    assert good == {("00",)*t} | {base[i:]+base[:i] for i in range(t)}


def check():
    ordinary, terminal = table()
    print("Core: 24 ordinary routes and 20 terminal candidates")
    for s in range(2, 10):
        for a, b in product(range(max(1, s-2), s+2), range(s, s+3)):
            expanded(s, a, b)
    for t in range(3, 10):
        projections(t)
    print("Expanded pieces: s=2..9, max(1,s-2)<=a<=s+1, s<=b<=s+2")
    print("Connected projections within the loss budget: t=3..9")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    ordinary, terminal = table()
    print("word  missing_old  missing_marks")
    for word, r, marks in ordinary:
        print(word, r, marks or "-")
    print("terminal  entry  start  word  missing_old  other_missing_marks")
    for m, h, x, word, r, marks in terminal:
        print(m, h, x, word, r, marks or "-")
