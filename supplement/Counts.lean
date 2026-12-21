/- Index arithmetic for the two sets of chords in the supplement.
   Positions are one-based. List indices in the last result are zero-based.
   Uses Lean 4.24.0 and Std only. -/
import Std

namespace CycleCounts

def start (k i : Nat) := 3 + i * (k + 1)
def landing (k j d : Nat) := start k j + d + 1

theorem spacing {k i j : Nat} (h : i < j) :
    start k i + (k+1) ≤ start k j := by
  have h' := Nat.mul_le_mul_right (k+1) (show i+1 ≤ j from h)
  rw [Nat.add_mul, Nat.one_mul] at h'
  unfold start
  omega

theorem fits {k j M d : Nat} (hj : j ≤ M) (hd : d ≤ k) :
    landing k j d ≤ 3 + (M+1)*(k+1) := by
  have hs := spacing (k := k) (show j < M+1 by omega)
  unfold landing start at *
  omega

theorem admissible {k i j d : Nat} (hd : d ≤ k) :
    (start k i < landing k j d ∧ landing k j d ≤ start k i + k + 1) ↔ i = j := by
  unfold landing
  constructor
  · intro h
    by_cases hij : i < j
    · have := spacing (k := k) hij
      omega
    by_cases hji : j < i
    · have := spacing (k := k) hji
      omega
    omega
  · rintro rfl
    omega

/-- Losses contributed by a fixed first chord and a given list of second chords. -/
def allowedLosses (k i : Nat) (d : Nat → Nat) (js : List Nat) : List Nat :=
  js.filterMap fun j =>
    if start k i < landing k j (d j) ∧ landing k j (d j) ≤ start k i + k + 1 then
      some (landing k j (d j) - start k i - 1)
    else none

theorem exact_matches {k : Nat} {d : Nat → Nat} (hd : ∀ j, d j ≤ k)
    (i : Nat) (js : List Nat) :
    allowedLosses k i d js = (js.filter fun j => decide (i = j)).map d := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    unfold allowedLosses at *
    by_cases h : i = j
    · subst j
      have he : landing k i (d i) - start k i - 1 = d i := by unfold landing; omega
      simp [admissible (hd i), he, ih]
    · simp [admissible (hd j), h, ih]

end CycleCounts
#print axioms CycleCounts.spacing
#print axioms CycleCounts.fits
#print axioms CycleCounts.admissible
#print axioms CycleCounts.exact_matches
