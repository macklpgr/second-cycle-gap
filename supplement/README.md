# Prescribing the numbers of near-spanning cycles

[Two-page proof](counts.pdf) · [LaTeX source](counts.tex) · [Main paper, version 2](../main.pdf)

For any specified counts at lengths n, n−1, …, n−K, with a positive count at n, the supplement constructs a simple 3-connected graph of minimum degree three at every sufficiently large order. Counts refer to undirected edge sets. The bound depends on the requested counts. When each count is zero or one, the order threshold is quadratic in K.

## Example

From the repository root, run the following in Python 3.10 or later.

```python
from supplement.counts import construct, cycle_counts

graph = construct((3, 0, 5, 1, 0, 4))
assert len(graph) == 257
assert cycle_counts(graph, 5) == (3, 0, 5, 1, 0, 4)
```

The result is a list of neighbour sets, indexed from zero. Pass a nonnegative integer as `extra` to increase the order by that amount. For counts all in {0, 1}, set `star=True` to use the shorter construction. The base graph comes from [shifted.py](../shifted.py).

## Checks

Run these commands from the repository root with assertions enabled and Lean 4.24.0.

```sh
python3 -B supplement/counts.py
lean -j1 supplement/Counts.lean
cd supplement
shasum -a 256 -c SHA256SUMS
pdflatex -no-shell-escape counts.tex
pdflatex -no-shell-escape counts.tex
```

The [finite replay](check.log) includes 5,012 path tests and 98 whole graphs. The whole-graph counter uses the adjacency sets alone. It chooses the edges in increasing order of their earlier endpoint. Every processed vertex has degree zero or two. Until a cycle closes, the chosen edges form paths with paired ends. A cycle can close only when there is a single path. All undecided edges are then absent. Merging identical states adds the multiplicities of disjoint partial choices. This counts each undirected edge set once.

The four [Lean results](Counts.lean) check the spacing, index range and the list of losses selected by the admissible pairs. The [axiom report](axioms.txt) lists their dependencies. The chain replacement and path classification arguments are written proofs.

This supplement was prepared after the first [Hexagon deposit](https://hexagonmath.org/abs/2612.05627v1). The deposited PDF and the original v2 files are unchanged. Codex developed the proof and code. Claude Opus 5.6 reviewed the proof and suggested the shorter spacing. This is primarily AI-generated work with no recorded human mathematical verification or peer review.
