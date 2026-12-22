"""Hamilton-order labels for the asymmetric ring. Print a graph or a pair of cycles."""
import argparse
from dataclasses import dataclass


def edge(a, b):
    return (a, b) if a < b else (b, a)


def ring_edges(order):
    return {edge(x, y) for x, y in zip(order, order[1:] + order[:1])}


@dataclass
class Block:
    q: int
    old: list
    ports: dict

    def expand(self, word):
        """Replace each marked step by its actual chain, respecting direction."""
        out = [self.old[int(word[0])]]
        for x, y in zip(word, word[1:]):
            run = self.ports.get(min(x, y) + max(x, y), [])
            out.extend(run if x < y else reversed(run))
            out.append(self.old[int(y)])
        return out


def sizes(s, extra=0, pad="23"):
    if s < 2 or extra < 0 or pad not in ("23", "45"):
        raise ValueError("need gap >= 2, nonnegative padding and chain 23 or 45")
    # Use block 1 for the 45 convention, as in the v2 graph generator.
    return [(max(1, s-2) + extra * (i == 0 and pad == "23"),
             s + extra * (i == 1 and pad == "45")) for i in range(s+1)]


def make(s, pairs):
    if s < 2 or len(pairs) != s+1:
        raise ValueError("expected s+1 pairs and s >= 2")
    blocks = []
    n = 0
    for a, b in pairs:
        if a < max(1, s-2) or b < s:
            raise ValueError("chain too short")
        q = n
        n += 2  # q and u
        old, ports = [], {}
        for x in range(9):
            old.append(n)
            n += 1
            if x in (2, 4, 7):
                length = {2: a, 4: b, 7: s-1}[x]
                ports[f"{x}{x+1}"] = list(range(n, n+length))
                n += length
        blocks.append(Block(q, old, ports))
    cycle = list(range(n))
    edges = ring_edges(cycle)
    for i, block in enumerate(blocks):
        edges.add(edge(block.q+1, blocks[(i+1) % (s+1)].q))
        for x, y in [(0, 6), (1, 4), (2, 5), (3, 8), (4, 7)]:
            edges.add(edge(block.old[x], block.old[y]))
        for chain in block.ports.values():
            for p in chain:
                edges.add(edge(p, blocks[(i+2) % (s+1)].q))
    # Omitting old 7 and the 78 ports works for every permitted b.
    word = "014325678" if pairs[0][1] == s else "06541238"
    other = [0, 1] + blocks[0].expand(word) + cycle[blocks[1].q:]
    return n, sorted(edges), cycle, other, blocks


def encode(n, edges, cycle, other, blocks):
    graph = f"{n} {len(edges)}\n" + "".join(f"{x} {y}\n" for x, y in edges)
    walks = "".join(" ".join(map(str, p + p[:1])) + "\n" for p in (cycle, other))
    return graph, walks


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("gap", type=int)
    parser.add_argument("--extra", type=int, default=0)
    parser.add_argument("--pad", choices=("23", "45"), default="23")
    parser.add_argument("--cycles", action="store_true")
    args = parser.parse_args()
    lengths = sizes(args.gap, args.extra, args.pad)
    print(encode(*make(args.gap, lengths))[int(args.cycles)], end="")
