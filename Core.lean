/- Exact finite certificate for the 9-vertex core. Lean standard library.
   A path is a list of distinct vertices, with every consecutive pair
   adjacent in the undirected graph defined below. No imported solver data. -/
import Std
namespace GKNCore

def chords : List (Nat × Nat) := [(0,6),(1,4),(2,5),(3,8),(4,7)]

def adjacent (a b : Nat) : Bool :=
  a+1 == b || b+1 == a || chords.contains (a,b) || chords.contains (b,a)

def follows (a : Nat) : List Nat → Prop
  | [] => True
  | b::t => adjacent a b = true ∧ follows b t

def rootedPath (t : List Nat) : Prop :=
  (0::t).Nodup ∧ (0::t) ⊆ List.range 9 ∧ follows 0 t

def uses (a b : Nat) : List Nat → Bool
  | u::v::t =>
    ((u == a && v == b) || (u == b && v == a)) || uses a b (v::t)
  | _ => false

def neighbours (a : Nat) := (List.range 9).filter (adjacent a)

-- The suffixes include the empty suffix. 'seen' excludes the current vertex.
def search : Nat → Nat → List Nat → List (List Nat)
  | 0, _, _ => [[]]
  | fuel+1, a, seen => [] :: (neighbours a).flatMap fun b =>
      if b ∈ a::seen then [] else (search fuel b (a::seen)).map (b :: ·)

private theorem size_bound {l r : List Nat} (h : l.Nodup) (s : l ⊆ r) :
    l.length ≤ r.length := by
  induction l generalizing r with
  | nil => simp
  | cons a t ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp h
    obtain ⟨hr, hs⟩ := List.cons_subset.mp s
    have sub : t ⊆ r.erase a := by
      intro b hb
      have ne : b ≠ a := by intro e; exact ha (e ▸ hb)
      exact (List.mem_erase_of_ne ne).mpr (hs hb)
    have hlen := ih ht sub
    rw [List.length_erase_of_mem hr] at hlen
    cases r with
    | nil => simp at hr
    | cons => simp only [List.length_cons] at *; omega

private theorem complete {a fuel : Nat} {t seen : List Nat}
    (hn : (a::t).Nodup) (hs : t ⊆ List.range 9) (hf : follows a t)
    (hd : ∀ b ∈ t, b ∉ seen) (hl : t.length ≤ fuel) :
    t ∈ search fuel a seen := by
  induction t generalizing a fuel seen with
  | nil => cases fuel <;> simp [search]
  | cons b t ih =>
    cases fuel with
    | zero => simp at hl
    | succ fuel =>
      obtain ⟨ha, ht⟩ := List.nodup_cons.mp hn
      obtain ⟨hb, hs'⟩ := List.cons_subset.mp hs
      obtain ⟨hab, hbt⟩ := hf
      have fresh : b ∉ a :: seen := by
        intro h
        rcases List.mem_cons.mp h with eq | mem
        · exact ha (List.mem_cons.mpr (.inl eq.symm))
        · exact hd b (by simp) mem
      have disj : ∀ c ∈ t, c ∉ a::seen := by
        intro c hc hc'
        rcases List.mem_cons.mp hc' with eq | mem
        · exact ha (List.mem_cons.mpr (.inr (eq ▸ hc)))
        · exact hd c (List.mem_cons.mpr (.inr hc)) mem
      rw [search]
      refine List.mem_cons.mpr (.inr (List.mem_flatMap.mpr ⟨b, ?_, ?_⟩))
      · exact List.mem_filter.mpr ⟨hb,hab⟩
      · rw [if_neg fresh]
        exact List.mem_map.mpr ⟨t, ih ht hs' hbt disj (by simpa using hl), rfl⟩

theorem enumerated {t : List Nat} (hp : rootedPath t) : t ∈ search 8 0 [] := by
  obtain ⟨hn,hs,hf⟩ := hp
  have hl := size_bound hn hs
  simp only [List.length_cons, List.length_range] at hl
  exact complete hn (List.cons_subset.mp hs).2 hf (by simp) (by omega)

-- The three implications in the second part forbid each possible broken mark
-- when the endpoint lies at one of its two ends and the other marks are used.
set_option synthInstance.maxSize 10000 in
def check (t : List Nat) : Bool :=
  let p := 0::t
  decide (
    (p.getLast? = some 8 → uses 2 3 p = true → uses 4 5 p = true →
      uses 7 8 p = true → p = List.range 9) ∧
    (p.length = 9 →
     ((p.getLast? = some 2 ∨ p.getLast? = some 3) →
       uses 4 5 p = true → uses 7 8 p = true → uses 2 3 p = true) ∧
     ((p.getLast? = some 4 ∨ p.getLast? = some 5) →
       uses 2 3 p = true → uses 7 8 p = true → uses 4 5 p = true) ∧
     ((p.getLast? = some 7 ∨ p.getLast? = some 8) →
       uses 2 3 p = true → uses 4 5 p = true → uses 7 8 p = true)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem finite_check : (search 8 0 []).all check = true := by decide +kernel

theorem core {t : List Nat} (hp : rootedPath t) :
    let p := 0::t
    (p.getLast? = some 8 → uses 2 3 p = true → uses 4 5 p = true →
      uses 7 8 p = true → p = List.range 9) ∧
    (p.length = 9 →
     ((p.getLast? = some 2 ∨ p.getLast? = some 3) →
       uses 4 5 p = true → uses 7 8 p = true → uses 2 3 p = true) ∧
     ((p.getLast? = some 4 ∨ p.getLast? = some 5) →
       uses 2 3 p = true → uses 7 8 p = true → uses 4 5 p = true) ∧
     ((p.getLast? = some 7 ∨ p.getLast? = some 8) →
       uses 2 3 p = true → uses 4 5 p = true → uses 7 8 p = true)) := by
  have h := List.all_eq_true.mp finite_check t (enumerated hp)
  simpa only [check, decide_eq_true_eq] using h

def loss (r : Nat) (p : List Nat) : Nat :=
  (9 - p.length) + (if uses 2 3 p then 0 else r - 2) +
    (if uses 4 5 p then 0 else r) + (if uses 7 8 p then 0 else r - 1)

def shortCheck (t : List Nat) : Bool :=
  let p := 0::t
  decide (p.getLast? = some 8 → p ≠ List.range 9 → 3 ≤ loss 3 p)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem short_check : (search 8 0 []).all shortCheck = true := by decide +kernel

theorem shorter {t : List Nat} {r : Nat} (hr : 3 ≤ r) (hp : rootedPath t)
    (hend : (0::t).getLast? = some 8) (hdiff : 0::t ≠ List.range 9) :
    r ≤ loss r (0::t) := by
  have h := List.all_eq_true.mp short_check t (enumerated hp)
  simp only [shortCheck, decide_eq_true_eq] at h
  have h3 := h hend hdiff
  have missing : uses 2 3 (0::t) = true → uses 4 5 (0::t) = true →
      uses 7 8 (0::t) = true → False :=
    fun a b c => hdiff ((core hp).1 hend a b c)
  cases h23 : uses 2 3 (0::t) <;> cases h45 : uses 4 5 (0::t) <;>
    cases h78 : uses 7 8 (0::t) <;> simp [loss, h23, h45, h78] at h3 missing ⊢ <;> omega

-- For all three chain lengths positive and the first and third at least
-- R−2 and R−1, these sharp bounds control every nonstandard 0-to-8 path.
-- The penultimate conjunct also identifies the unique shortened route.
set_option synthInstance.maxSize 10000 in
def sharpen (t : List Nat) : Bool :=
  let p := 0::t
  decide (p.getLast? = some 8 →
    (uses 2 3 p = false → uses 4 5 p = true → uses 7 8 p = true → p.length ≤ 7) ∧
    (uses 2 3 p = true → uses 4 5 p = false → uses 7 8 p = true →
      p.length = 9 → p = [0,1,4,3,2,5,6,7,8]) ∧
    (uses 2 3 p = true → uses 4 5 p = true → uses 7 8 p = false → p.length ≤ 8))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem sharpen_check : (search 8 0 []).all sharpen = true := by decide +kernel

def cost (a b c : Nat) (p : List Nat) : Nat :=
  (9 - p.length) + (if uses 2 3 p then 0 else a) +
    (if uses 4 5 p then 0 else b) + (if uses 7 8 p then 0 else c)

theorem sharp {t : List Nat} {a b c R : Nat} (hp : rootedPath t)
    (hend : (0::t).getLast? = some 8) (hr : 2 ≤ R) (ha : 1 ≤ a)
    (ha' : R ≤ a+2) (hb : R ≤ b+1) (hc : R ≤ c+1) (hcost : cost a b c (0::t) < R) :
    0::t = List.range 9 ∨ (b+1 = R ∧ 0::t = [0,1,4,3,2,5,6,7,8]) := by
  have h := List.all_eq_true.mp sharpen_check t (enumerated hp)
  simp only [sharpen, decide_eq_true_eq] at h
  obtain ⟨s23,s45,s78⟩ := h hend
  have orig := (core hp).1 hend
  have len := size_bound hp.1 hp.2.1
  rw [List.length_range] at len
  cases h23 : uses 2 3 (0::t) <;> cases h45 : uses 4 5 (0::t) <;>
    cases h78 : uses 7 8 (0::t) <;>
    simp only [cost, h23, h45, h78, if_true, Bool.false_eq_true, if_false,
      false_implies, true_implies, Bool.true_eq_false] at hcost s23 s45 s78 orig <;>
    first | exact .inl orig | exact .inr ⟨by omega, s45 (by omega)⟩ | omega

#print axioms sharp
#print axioms core
#print axioms shorter
end GKNCore
