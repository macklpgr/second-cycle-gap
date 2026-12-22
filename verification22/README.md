# Counting the longest alternative cycles

Mack Grenfell · Contributor · 22 December 2026  
[Six-page supplement](main.pdf) · [TeX](main.tex) · [Replay results](replay.txt)

In the first asymmetric ring of *A square-root gap between the two longest cycles*, what is the exact number of cycles at the next length? Equation (1) counts them even when the numbers of ports on chains 23 and 45 vary by block. The earlier supplement *Prescribing the numbers of near-spanning cycles* adds chords to prescribe a vector of counts. Here the ring keeps its original edges for the given chain lengths.

| Gap | Vertices | Edges | Counts at losses 0 through the gap | Graph | Two cycles | Added-edge witnesses |
|---:|---:|---:|---|---|---|---|
| 2 | 45 | 75 | [1, 0, 621] | [edges](graphs/gap-2.edges) | [cycles](graphs/gap-2.cycles) | [41](certificates/add-2.txt) |
| 3 | 68 | 116 | [1, 0, 0, 9812] | [edges](graphs/gap-3.edges) | [cycles](graphs/gap-3.cycles) | [64](certificates/add-3.txt) |
| 4 | 100 | 175 | [1, 0, 0, 0, 75025] | [edges](graphs/gap-4.edges) | [cycles](graphs/gap-4.cycles) | [96](certificates/add-4.txt) |

Loss is the number of omitted vertices. A cycle is a simple undirected edge set. The order-45 graph is a counterexample to Thomassen's deletion and contraction conjecture. All 75 edges have [individual results](certificates/operations.csv). Wind had already disproved the conjecture. No smallest-order claim is made.

**AI disclosure.** OpenAI Codex prepared the mathematics, code, checks and text from earlier AI-assisted research for Mack Grenfell. This is primarily AI-generated work. There is no claim of human mathematical verification, peer review, formal certification or priority.

## Offline replay

Start in this folder. No parent files, downloads or external papers are needed. The checks read the supplied data without overwriting it. Use Python 3.10 or later with assertions enabled.

```sh
python3 -B checks/replay.py
```

This standard-library run regenerates the graphs in memory, checks the witnesses, tests all pairs of vertex deletions on the three graphs, and counts cycles directly from their edges. It recomputes both Hamilton counts for every edge operation. It also checks the local tables, projections, insertion routes and 16 further graphs. Run `python3 -B checks/counts.py` to print the individual core paths.

With the Python bindings for Z3 already installed, the following runs the same tests plus a separate decision method. The block redesign test on page 6 requires a C++17 compiler and no solver. The recorded [output](replay.txt) comes from these commands with Python 3.15.2, Z3 5.3.2 and Apple Clang 17. The standard-library run was also tested on Python 3.10.9.

```sh
python3 -B checks/replay.py --sat
work=$(mktemp -d)
c++ -O3 -std=c++17 checks/redesign.cpp -o "$work/redesign"
"$work/redesign"
rm "$work/redesign"
rmdir "$work"
```

The solver version and selected witnesses can vary. Unknown solver results fail the replay. The negative solver answers have no standalone proof traces. All three base counts and the 150 operations also have a solver-free enumeration.

To check file integrity use `shasum -a 256 -c SHA256SUMS` or `sha256sum -c SHA256SUMS`. To rebuild the PDF separately, use pdfLaTeX with the packages listed at the top of the TeX source, including mathpazo, microtype and TikZ.

```sh
build=$(mktemp -d)
pdflatex -no-shell-escape -halt-on-error -output-directory="$build" main.tex
pdflatex -no-shell-escape -halt-on-error -output-directory="$build" main.tex
printf '%s\n' "$build/main.pdf"
```

## Graphs and certificates

Each edge file starts with `n m` and has one pair `u v` with `0 <= u < v < n` per edge. The global labels follow the Hamilton cycle starting at junction 0. Labels 1 and 2 are its following vertex and the first old vertex, respectively. The local digits in the paper restart in every piece. A cycle line repeats the start at the end. The two lines in each cycle file are the Hamilton cycle and one longest alternative.

For example, these commands print the edges and cycles for two extra vertices at gap three. Lengthening chain 45 in block 1 follows the version 2 generator. The separate calculation using chain 23 in block 0 is the default. The two graphs have the same order, 70, but respectively 9,811 and 8,706 cycles of length 67.

```sh
python3 -B checks/graphs.py 3 --extra 2 --pad 45
python3 -B checks/graphs.py 3 --extra 2 --pad 45 --cycles
python3 -B checks/graphs.py 3 --extra 2 --pad 23
```

For arbitrary permitted lengths, `graphs.make(s, pairs)` in [graphs.py](checks/graphs.py) takes one pair of port counts for 23 and 45 per block. Chain 78 has exactly `s-1` ports. [counts.py](checks/counts.py) implements equation (1) as `formula(s, pairs)`.

* Each insertion line gives the two ends of a new edge, then a closed walk checked to be a simple cycle of loss below the gap. The files retain one earlier solver witness per target. The distribution on page 5 describes those particular choices. To generate fresh valid rows for gap two, run `python3 -B checks/decision.py 2` with Z3. Gaps three and four work the same way.
* The CSV gives the edge, its membership in the Hamilton cycle, the deletion count and witness, then the contracted edge total, count and witness. Merge the larger endpoint into the smaller, remove loops and duplicate edges, then decrease labels above the larger endpoint by one. A blank witness denotes zero cycles. Each positive count is one.
* [additions.py](checks/additions.py) expands the general insertion argument on base and padded examples through gap 16. For arbitrary gaps at least three that argument concerns edges from the specified unpadded block's vertex to its own piece or any junction. The three base certificates cover all targets, including other interiors.
* [redesign.cpp](checks/redesign.cpp) exhausts a necessary chord-cover condition only for blocks with three external junctions. It covers 1–14 internal vertices at gap two, 1–16 at gap three and 1–19 at gap four. Page 6 justifies the pruning rules. This does not settle the minimum-degree-four problem or exclude smaller graphs in general.

## What the checks establish

The [frontier counter](checks/frontier.py) receives just the order, edges and loss limit. It decides each edge once. At partial degree zero a vertex may be omitted, otherwise a vertex of partial degree d must take exactly 2−d later edges to be included. The two ends of any unfinished path are paired. Joining paired ends closes a cycle. Acceptance then requires no other open path, and all untouched vertices are charged as omissions. Equal states have the same completions and their multiplicities add. Page 4 gives the counting argument.

The [Z3 check](checks/decision.py) uses an edge bit for selection and a vertex bit for omission. At each vertex the incident sum plus twice the omission bit equals two. At most k vertices may be omitted. For an alternative cycle it requires a selected chord. This excludes exactly the prescribed cycle among simple cycles. For deletions and contractions it imposes no chord requirement and takes k equal to zero.

Each model is a union of cycles. A component of size at least n−k is tested as a witness. Each smaller component is forbidden as a complete edge set, since a longer simple cycle cannot contain it. If both sides of its cut have more than k vertices, two crossings are necessary. Each rejection removes the current assignment and preserves all eligible single cycles. The finite test therefore terminates. As a regression check, [replay.py](checks/replay.py) compares the full count vectors and 360 decisions with direct enumeration on 120 small graphs, fixing the least vertex first and taking only one direction.

## Sources and scope

* M. Grenfell, [*A square-root gap between the two longest cycles*](https://hexagonmath.org/abs/2612.05627v1), manuscript version 2, 21 December 2026, Theorem 1 and Sections 2–3. The manuscript version and the Hexagon deposit suffix use separate numbering. The asymmetric ring, the transfer argument and the three base multiplicities precede this supplement. The count proof here treats equality in the transfer bound.
* [Girão, Kittipassorn and Narayanan, Conjecture 4.1](https://arxiv.org/abs/1709.04895v2) asks for a constant gap bound. [Wang, Yang, Yu and Zheng, Theorem 1](https://arxiv.org/abs/2607.01738v1) concerns a universal upper bound. Neither an upper bound nor an unrestricted order search is part of this replay.
* [Zhan, Theorem 2](https://arxiv.org/abs/2609.05468v1) uses cyclic attachment counts to exclude a range of lengths while allowing multiple Hamilton cycles. The present multiplicity concerns the first length below a unique Hamilton cycle.
* [Thomassen](https://doi.org/10.1017/S0963548300002182) posed the edge question. [Goedgebeur, Meersman and Zamfirescu, Section 3.1.3](https://arxiv.org/abs/1812.05650v2) connect it to Royle's question. [Wind, Proposition 3 and Sections 6–7](https://arxiv.org/abs/2612.25268v1) gives the equivalence, the crossing criterion and a precedent for counting unfinished paths. Wind's triangle-free examples have stronger degree restrictions than the 45-vertex graph.

The edge lists and displayed cycles are regenerated from the construction. The CSV and insertion files reformat computational evidence from 22 December 2026. Codex adapted the earlier checks, treated both padding conventions together and generalized the delayed-endpoint search to the three loss budgets. The written count and lifting arguments stand independently of the whole-graph runs. The finite block exclusions depend on the C++ search.
