import Std
namespace GKNBounds

-- A path system with a positive shift total divisible by the number of
-- junctions must pay for at least one lap. Express the scale as a/b.
theorem noShift {t r a b S L : Nat} (ht : a*r < b*t)
    (lap : t ∣ S) (budget : b*S ≤ a*L) (near : L ≤ r) : S = 0 := by
  by_cases h : S = 0
  · exact h
  · have h1 := Nat.le_of_dvd (Nat.pos_of_ne_zero h) lap
    have h2 := Nat.mul_le_mul_left b h1
    have h3 := Nat.mul_le_mul_left a near
    omega

-- On the asymmetric ring, a 00 block at index i forces 11 at i+1
-- when exactly one incidence moves forward from each junction.
theorem successor {a b c d : Nat} (first : a ≤ b) (next : c ≤ d)
    (one : b+c = 1) (bit : d ≤ 1) :
    (a = 0 ∧ b = 0) ↔ (c = 1 ∧ d = 1) := by
  omega

-- Any two blocks 00 among a cyclically ordered connected system would
-- create two cuts. With at most one 00 we pay for at least t−1 changes.
theorem changes {t n00 n01 n11 L : Nat} (total : t = n00+n01+n11)
    (atMostOne : n00 ≤ 1) (charge : n01+n11 ≤ L) : t ≤ L+1 := by
  omega

-- The counting step for the degree-three-or-four construction.
-- s = omitted singletons, p = selected port-to-subdivision edges,
-- P = selected port edges, EA = excess at large pieces,
-- E = total excess, F = missing intergroup tour edges.
theorem groupCount {r s p P EA E F : Nat} (omitted : s ≤ r)
    (capacity : E ≤ s+p) (subdivisions : EA+p ≤ E+s)
    (ports : P+s ≤ r+2*EA) (subset : p ≤ P) (tour : F ≤ s+E) :
    EA ≤ 2*s ∧ P ≤ 4*r ∧ P+F ≤ 10*r := by
  omega

#print axioms noShift
#print axioms successor
#print axioms changes
#print axioms groupCount
end GKNBounds

namespace GKNBounds

-- Measured in half-units of h. The port-path obstruction rules out
-- dropping only the ordinary exit and using a single port.
theorem fullPiece {a b m : Nat} (ha : a ≤ 1) (hb : b ≤ 1)
    (positive : a+b+2 ≤ 2+m) (parity : 2 ∣ (a+b+m))
    (changed : 0 < a+b+m) (noPath : a = 0 → b = 1 → m ≠ 1) :
    3*b+1 ≤ 2*m := by
  omega

-- Sums over a changed cycle in the projection. The full-visit deficit
-- is at least half the weighted girth. Lost vertices pay for exceptions.
theorem weighted {h r g loss deficit excess : Nat}
    (girth : g = 8*h*r+2) (miss : loss ≤ r)
    (cycle : g ≤ 2*deficit) (budget : excess ≤ 4*h*loss)
    (score : deficit ≤ excess) : False := by
  have cap := Nat.mul_le_mul_left (4*h) miss
  rw [Nat.mul_assoc 8 h] at girth
  rw [Nat.mul_assoc 4 h, Nat.mul_assoc 4 h] at cap
  rw [Nat.mul_assoc 4 h] at budget
  omega

#print axioms fullPiece
#print axioms weighted
end GKNBounds
