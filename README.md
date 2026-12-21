# A square-root gap between the two longest cycles

Mack Grenfell · Version 2 · 21 December 2026 · [Paper](main.pdf) · [Source](main.tex)

For a Hamilton cycle C in a graph of order n, the gap is n minus the number of vertices in the longest cycle different from C. The graphs here disprove Conjecture 4.1 of Girão, Kittipassorn and Narayanan.

Every integer gap r ≥ 2 occurs at each order n ≥ max{45, (r+1)(3r+8)} with minimum degree and connectivity three. The longest alternative can be unique at n ≥ (r+2)(3r+11)−1. The paper gives separate thresholds when girth five is also required. A further construction gives unbounded gaps even with every degree three or four, connectivity three, girth five and both longest cycles unique at their respective lengths.

Theorem 10 keeps both uniqueness conclusions and the same degree and connectivity constraints while the girth grows asymptotically as log₂ n. The gap in this separate sequence can be taken asymptotic to log n divided by the product of log log n and log log log n, with logs to base two.

## Replay

Use Lean 4.24.0 with Std and Python 3.10 or later. Run Python with assertions enabled. No external solver is needed.

    lean -j1 Core.lean
    lean -j1 Ring.lean
    lean -j1 Bounds.lean
    python3 -B family.py 3 --check
    python3 -B family.py 4 --order 190 --check
    python3 -B family.py 100 --check
    python3 -B shifted.py
    python3 -B long_girth.py
    pdflatex -no-shell-escape main.tex
    pdflatex -no-shell-escape main.tex

The [dependency report](axioms.txt) lists the Lean theorems checked. The [finite replay](replay.log) records all 51 graph instances and counts by loss up to the target gap.

## Generating a graph

For example, this generates the 68-vertex asymmetric graph of gap three, then prints the vertex order of its two displayed cycles.

    from shifted import make
    adj, blocks, hamilton, other = make(3, 0, "gap")
    print(len(adj), len(hamilton), len(other))
    print(hamilton, other)

The adjacency list consists of sets of neighbours. The first len(blocks) labels starting at zero are the junctions. The parameters of make are r, the number of extra ports beyond the stated order, and the construction name.

| Name | Construction |
| --- | --- |
| gap | Asymmetric ring with one large piece per block |
| unique | Asymmetric ring with one shortest 45 chain |
| girth | Symmetric ring with scaled shifts and girth five |
| uniform | Symmetric unit shifts, r ports per chain, optional junctions=t with t ≥ r |
| unit | Symmetric unit shifts and one shortest 45 chain |

The original family.py script generates the uniform construction with t = r and labels vertices in Hamiltonian order. Without --check it prints the order and edge count followed by pairs of labels. Its padding goes on a 23 chain. The shifted.py examples instead put padding on an undistinguished 45 chain.

## Scope of the checks

For each graph, shifted.py checks the two displayed cycles, order and minimum degree. It tests connectivity by searching for articulation points after every single deletion for t ≥ 3. It verifies the girth-five examples by breadth-first search, testing each threshold and one vertex above it for 2 ≤ r ≤ 10.

A cycle with at most r omissions meets each block, so junction capacity forces one path per block. The script enumerates all such paths between distinct junctions, using the actual adjacency list. It combines them by tracking degrees, connectivity and loss, forbidding premature cycle closure. In particular the 68-vertex example has one Hamilton cycle, no cycles of lengths 67 and 66, and 9,812 cycles of length 65.

Core.lean proves the finite path search exhaustive. Its sharp theorem covers unequal chain lengths and identifies the unique shortened alternative. Bounds.lean checks consequences of the transfer and loss inequalities, including the count of changed intergroup edges in the bounded-degree proof. It also checks the full-piece score and weighted contradiction in Theorem 10.

The [expansion checks](girth.log) test the unmarked girth, distances, two explicit paths, chord crossings and coverage for 17 local cores through girth 205. For the nine smallest cores the script also searches for alternative marked paths and checks the unique bypass.

Ring.lean treats the all-orders uniform unit-shift construction. Read each chain from the lower numbered endpoint. Each row records the incoming edge and the edge to the next junction. Append the final chain edge. Together with the other edge bits these lists give the Half records. A cycle with fewer than r omissions meets each copy and its exterior, so it crosses each cut at least twice. The six circuit exclusions in Half.Valid follow because no internal closed circuit belongs to such a cycle. Group the two copies assigned to each junction. The extra exits of the preceding group enter this junction. These and the ordinary exits total at most two. Taking the first incoming count from the last group gives the cyclic hypothesis in GKN.ring, for any number of junctions at least r. The theorem forces the designated bits.

The passage from graph cycles to the Lean hypotheses, the general construction and connectivity proofs, and the assembly of the bounded-degree graphs are written arguments. The very large bounded-degree graphs were not generated.

The research and writing were primarily AI-generated. Claude Opus 5.6 suggested the unit-shift connectivity proof, separate uniqueness and girth thresholds, the nine-port extension and the uniform fixed-gap degree observation. Codex checked these points, developed the further improvements and ran the tests. The asymmetric and bounded-degree constructions predate that review. No human mathematical verification or peer review is claimed.
