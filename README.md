# A square-root gap between the two longest cycles

Mack Grenfell · 21 December 2026 · [Paper](main.pdf) · [Source](main.tex)

The paper gives an explicit counterexample family to Conjecture 4.1 of Girão, Kittipassorn and Narayanan. For any integer r ≥ 2, every order from 6r² + 19r admits a graph of minimum degree three with a unique Hamilton cycle and longest alternative of length n − r. Theorem 2 changes the junctions to get vertex connectivity three, girth five and uniqueness of the longest alternative simultaneously for r ≥ 10 at the stated larger orders.

## Replay

Use Lean 4.24.0 with Std and Python 3.10 or later. No solver is required.

    lean -j1 Ring.lean
    python3 -B family.py 3 --check
    python3 -B family.py 4 --order 190 --check
    python3 -B family.py 100 --check
    python3 -B shifted.py
    pdflatex -no-shell-escape main.tex
    pdflatex -no-shell-escape main.tex

The generator without --check prints the order and edge count followed by pairs of vertex numbers starting at zero in Hamiltonian order. The three checks compare sizes, degrees and the explicit alternative. The shifted script tests the 934, 937 and 1,091 vertex instances of Theorem 2. It checks girth and connectivity directly, enumerates paths across each two-piece block, and combines their loss counts subject to junction degrees. The counts allow disconnected choices. In each example there is only one selection at zero loss and one at the target loss, with no intervening selections.

## From a cycle to the Lean theorem

For Theorem 1 read each chain from the lower numbered endpoint. A row records a bit for the edge just before the port and a bit for its junction edge. Add the final chain edge. These lists and the other edge bits give the Half records. Every piece and its exterior are met, so the cycle crosses the cut at least twice. The six circuit exclusions in Half.Valid follow because an internal closed circuit cannot belong to a simple cycle meeting the exterior.

Group the two copies assigned to each junction. With unit shifts the extra exits of the preceding group enter this junction. The two ordinary bits and this incoming count total at most two. Taking the initial incoming count from the last group gives the cyclic condition in GKN.ring. A total loss below r implies a loss below r among the copies. The theorem forces the designated bits for every copy. See [dependency report](axioms.txt). The graph encoding, the equality witness and the shifted construction are proved in the text.

The mathematics and writing were primarily AI-generated. Checks are model-based and computational. No human mathematical verification or peer review is claimed.
