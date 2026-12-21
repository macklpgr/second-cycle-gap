import Std

/-!
An all-orders incidence certificate for the second-cycle construction.
For each half use bits for the ten ordinary core edges, two boundary
edges, and three lists of ports. A row of a port list stores the edge
from its left and the optional edge to the next junction. The closing
bit of the list is the edge from its last port to the right old vertex.

We use only necessary conditions on a near cycle. In particular, the
selection need not be connected. We require a cut of size at least two
at each half and exclude six specified internal circuits. The bridge
bits at its two ends need not even agree in this relaxation.
-/
namespace GKN

def evenDeg (d : Nat) : Prop := d = 0 ∨ d = 2
def absent (d : Nat) : Nat := if d = 0 then 1 else 0

theorem degTwo {d : Nat} (e : evenDeg d) (h : absent d = 0) : d = 2 := by
  unfold evenDeg at e
  unfold absent at h
  split at h <;> omega

inductive Chain where
  | finish (endBit : Nat)
  | port (incoming spoke : Nat) (rest : Chain)
  deriving Repr, DecidableEq

namespace Chain

def size : Chain → Nat
  | finish _ => 0
  | port _ _ t => t.size + 1

def left : Chain → Nat
  | finish e => e
  | port a _ _ => a

def right : Chain → Nat
  | finish e => e
  | port _ _ t => t.right

def extra : Chain → Nat
  | finish _ => 0
  | port _ b t => b + t.extra

def loss : Chain → Nat
  | finish _ => 0
  | port a b t => absent (a+b+t.left) + t.loss

def valid : Chain → Prop
  | finish e => e ≤ 1
  | port a b t => a ≤ 1 ∧ b ≤ 1 ∧ evenDeg (a+b+t.left) ∧ t.valid

def allOn : Chain → Prop
  | finish e => e = 1
  | port a b t => a = 1 ∧ b = 0 ∧ t.allOn

theorem bounds {c : Chain} (h : c.valid) : c.left ≤ 1 ∧ c.right ≤ 1 := by
  induction c with
  | finish e => exact ⟨h,h⟩
  | port a b t ih => exact ⟨h.1, (ih h.2.2.2).2⟩

theorem passive {c : Chain} (h : c.valid) (e : c.extra = 0) :
    (c.allOn ∧ c.left = 1 ∧ c.right = 1) ∨
    (c.left = 0 ∧ c.right = 0 ∧ c.loss = c.size) := by
  induction c with
  | finish a =>
    change a ≤ 1 at h
    by_cases he : a = 1
    · exact .inl ⟨he,he,he⟩
    · have hz : a = 0 := by omega
      exact .inr ⟨hz,hz,rfl⟩
  | port a b t ih =>
    simp only [extra] at e
    obtain ⟨ha,_,hd,ht⟩ := h
    unfold evenDeg at hd
    change ((a = 1 ∧ b = 0 ∧ t.allOn) ∧ a = 1 ∧ t.right = 1) ∨
      (a = 0 ∧ t.right = 0 ∧ absent (a+b+t.left) + t.loss = t.size + 1)
    rcases ih ht (by omega) with ⟨hon,hl,hr⟩ | ⟨hl,hr,hs⟩
    · exact .inl ⟨⟨by omega, by omega, hon⟩, by omega, hr⟩
    · right
      have h0 : a+b+t.left = 0 := by omega
      rw [h0, absent, hs]
      simp only [if_true]
      omega

theorem forced {c : Chain} (h : c.valid) (e : c.extra = 0) (k : c.loss < c.size) :
    c.allOn ∧ c.left = 1 ∧ c.right = 1 := by
  rcases passive h e with yes | no
  · exact yes
  · have := no.2.2
    omega

-- If the chain spans and uses one spoke, it breaks at exactly one end.
theorem splitEnd {c : Chain} (h : c.valid) (e : c.extra = 1) (l : c.loss = 0) :
    c.left + c.right = 1 := by
  induction c with
  | finish a => simp [extra] at e
  | port a b t ih =>
    obtain ⟨ha,hb,hd,ht⟩ := h
    simp only [extra] at e
    simp only [loss] at l
    have d := degTwo hd (by omega)
    have lim := bounds ht
    simp only [left, right]
    by_cases he : t.extra = 0
    · rcases passive ht he with yes | no
      · omega
      · omega
    · have := ih ht (by omega) (by omega)
      omega
end Chain

structure Half where
  e01 : Nat
  e12 : Nat
  e34 : Nat
  e56 : Nat
  e67 : Nat
  e06 : Nat
  e14 : Nat
  e25 : Nat
  e38 : Nat
  e47 : Nat
  c23 : Chain
  c45 : Chain
  c78 : Chain
  bridge : Nat
  normal : Nat
  deriving Repr

namespace Half

def extra (h : Half) := h.c23.extra + h.c45.extra + h.c78.extra

def d0 (h : Half) := h.bridge + h.e01 + h.e06
def d1 (h : Half) := h.e01 + h.e12 + h.e14
def d2 (h : Half) := h.e12 + h.c23.left + h.e25
def d3 (h : Half) := h.c23.right + h.e34 + h.e38
def d4 (h : Half) := h.e34 + h.c45.left + h.e14 + h.e47
def d5 (h : Half) := h.c45.right + h.e56 + h.e25
def d6 (h : Half) := h.e56 + h.e67 + h.e06
def d7 (h : Half) := h.e67 + h.c78.left + h.e47
def d8 (h : Half) := h.c78.right + h.normal + h.e38

def loss (h : Half) :=
    h.c23.loss + h.c45.loss + h.c78.loss +
    absent h.d0 + absent h.d1 + absent h.d2 + absent h.d3 + absent h.d4 +
    absent h.d5 + absent h.d6 + absent h.d7 + absent h.d8

structure Valid (h : Half) (r : Nat) : Prop where
  cut : 2 ≤ h.bridge + h.normal + h.extra
  bridge : h.bridge ≤ 1
  normal : h.normal ≤ 1
  bits : h.e01 ≤ 1 ∧ h.e12 ≤ 1 ∧ h.e34 ≤ 1 ∧ h.e56 ≤ 1 ∧ h.e67 ≤ 1 ∧
    h.e06 ≤ 1 ∧ h.e14 ≤ 1 ∧ h.e25 ≤ 1 ∧ h.e38 ≤ 1 ∧ h.e47 ≤ 1
  s23 : r ≤ h.c23.size
  s45 : r ≤ h.c45.size
  s78 : r ≤ h.c78.size
  v23 : h.c23.valid
  v45 : h.c45.valid
  v78 : h.c78.valid
  deg0 : evenDeg h.d0
  deg1 : evenDeg h.d1
  deg2 : evenDeg h.d2
  deg3 : evenDeg h.d3
  deg4 : evenDeg h.d4
  deg5 : evenDeg h.d5
  deg6 : evenDeg h.d6
  deg7 : evenDeg h.d7
  deg8 : evenDeg h.d8
  -- In order, exclude 23452, 3456783, 12541, 2387652, 1238741, 45674.
  loop0 : h.c23.allOn → h.c45.allOn → h.e34 + h.e25 ≤ 1
  loop2 : h.c45.allOn → h.c78.allOn → h.e34 + h.e56 + h.e67 + h.e38 ≤ 3
  loop3 : h.c45.allOn → h.e12 + h.e25 + h.e14 ≤ 2
  loop4 : h.c23.allOn → h.c78.allOn → h.e38 + h.e67 + h.e56 + h.e25 ≤ 3
  loop5 : h.c23.allOn → h.c78.allOn → h.e12 + h.e38 + h.e47 + h.e14 ≤ 3
  loop8 : h.c45.allOn → h.e56 + h.e67 + h.e47 ≤ 2

def designated (h : Half) : Prop :=
  h.bridge = 1 ∧ h.normal = 1 ∧ h.c23.allOn ∧ h.c45.allOn ∧ h.c78.allOn ∧
  h.e01 = 1 ∧ h.e12 = 1 ∧ h.e34 = 1 ∧ h.e56 = 1 ∧ h.e67 = 1 ∧
  h.e06 = 0 ∧ h.e14 = 0 ∧ h.e25 = 0 ∧ h.e38 = 0 ∧ h.e47 = 0

variable {r : Nat} {h : Half}

theorem ordinary (v : h.Valid r) (b : h.bridge = 1) (n : h.normal = 1)
    (e : h.extra = 0) (l : h.loss < r) : h.designated := by
  unfold extra at e
  unfold loss at l
  have s := v.s23
  have t := v.s45
  have u := v.s78
  obtain ⟨p,pl,pr⟩ := Chain.forced v.v23 (by omega) (by omega)
  obtain ⟨q,ql,qr⟩ := Chain.forced v.v45 (by omega) (by omega)
  obtain ⟨z,zl,zr⟩ := Chain.forced v.v78 (by omega) (by omega)
  refine ⟨b,n,p,q,z,?_⟩
  have ne := v.loop0 p q
  have a0 := v.deg0
  have a1 := v.deg1
  have a2 := v.deg2
  have a3 := v.deg3
  have a4 := v.deg4
  have a5 := v.deg5
  have a6 := v.deg6
  have a7 := v.deg7
  have a8 := v.deg8
  simp only [evenDeg,d0,d1,d2,d3,d4,d5,d6,d7,d8] at a0 a1 a2 a3 a4 a5 a6 a7 a8
  have := v.bits
  clear l
  omega

set_option maxHeartbeats 2000000 in
theorem switched (v : h.Valid r) (b : h.bridge = 1) (n : h.normal = 0)
    (e : h.extra = 1) (l : h.loss < r) : 1 ≤ h.loss := by
  apply Classical.byContradiction
  intro bad
  unfold loss at bad l
  have a0 := degTwo v.deg0 (by omega)
  have a1 := degTwo v.deg1 (by omega)
  have a2 := degTwo v.deg2 (by omega)
  have a3 := degTwo v.deg3 (by omega)
  have a4 := degTwo v.deg4 (by omega)
  have a5 := degTwo v.deg5 (by omega)
  have a6 := degTwo v.deg6 (by omega)
  have a7 := degTwo v.deg7 (by omega)
  have a8 := degTwo v.deg8 (by omega)
  simp only [d0,d1,d2,d3,d4,d5,d6,d7,d8] at a0 a1 a2 a3 a4 a5 a6 a7 a8
  have s := v.s23
  have t := v.s45
  have u := v.s78
  have l23 : h.c23.loss = 0 := by omega
  have l45 : h.c45.loss = 0 := by omega
  have l78 : h.c78.loss = 0 := by omega
  have hr : 0 < r := by omega
  clear l bad
  have lim := v.bits
  unfold extra at e
  rcases (show (h.c23.extra = 1 ∧ h.c45.extra = 0 ∧ h.c78.extra = 0) ∨
      (h.c23.extra = 0 ∧ h.c45.extra = 1 ∧ h.c78.extra = 0) ∨
      (h.c23.extra = 0 ∧ h.c45.extra = 0 ∧ h.c78.extra = 1) by omega) with
      ⟨x,y,z⟩ | ⟨x,y,z⟩ | ⟨x,y,z⟩
  · have hh := Chain.splitEnd v.v23 x l23
    obtain ⟨q,ql,qr⟩ := Chain.forced v.v45 y (by omega)
    obtain ⟨w,wl,wr⟩ := Chain.forced v.v78 z (by omega)
    have c2 := v.loop2 q w
    have c3 := v.loop3 q
    by_cases hs : h.c23.left = 0 <;> omega
  · obtain ⟨p,pl,pr⟩ := Chain.forced v.v23 x (by omega)
    have hh := Chain.splitEnd v.v45 y l45
    obtain ⟨w,wl,wr⟩ := Chain.forced v.v78 z (by omega)
    have c4 := v.loop4 p w
    have c5 := v.loop5 p w
    by_cases hs : h.c45.left = 0 <;> omega
  · obtain ⟨p,pl,pr⟩ := Chain.forced v.v23 x (by omega)
    obtain ⟨q,ql,qr⟩ := Chain.forced v.v45 y (by omega)
    have hh := Chain.splitEnd v.v78 z l78
    have c8 := v.loop8 q
    omega

theorem exitBound (v : h.Valid r) : 1 ≤ h.normal + h.extra := by
  have := v.cut
  have := v.bridge
  omega

theorem classify (v : h.Valid r) (one : h.normal + h.extra = 1) (l : h.loss < r) :
    (h.extra = 0 → h.designated) ∧ h.extra ≤ h.loss := by
  have cut := v.cut
  have lim := v.bridge
  have b : h.bridge = 1 := by omega
  constructor
  · intro e
    exact ordinary v b (by omega) e l
  · by_cases zero : h.extra = 0
    · omega
    · have := switched v b (by omega) (by omega) l
      omega
end Half

-- Group the two halves assigned to the same junction, NOT the two
-- halves joined at their vertices 0.
structure Junction where
  a : Half
  b : Half

namespace Junction
def loss (q : Junction) := q.a.loss + q.b.loss
def sent (q : Junction) := q.a.extra + q.b.extra
def designated (q : Junction) := q.a.designated ∧ q.b.designated

structure Fits (q : Junction) (r received : Nat) : Prop where
  va : q.a.Valid r
  vb : q.b.Valid r
  capacity : q.a.normal + q.b.normal + received ≤ 2

variable {q : Junction} {r i : Nat}

theorem mono (v : q.Fits r i) : i ≤ q.sent := by
  have aa := Half.exitBound v.va
  have bb := Half.exitBound v.vb
  have cc := v.capacity
  unfold sent
  omega

theorem equal (v : q.Fits r i) (e : i = q.sent) (l : q.loss < r) :
    (i = 0 → q.designated) ∧ i ≤ q.loss := by
  have aa := Half.exitBound v.va
  have bb := Half.exitBound v.vb
  have cc := v.capacity
  unfold sent at e
  unfold loss at l ⊢
  obtain ⟨origA,lossA⟩ := Half.classify v.va (by omega) (by omega)
  obtain ⟨origB,lossB⟩ := Half.classify v.vb (by omega) (by omega)
  constructor
  · intro z
    exact ⟨origA (by omega), origB (by omega)⟩
  · omega
end Junction

def losses : List Junction → Nat
  | [] => 0
  | q::t => q.loss + losses t

-- Count the transfers into the first junction and out of the last.
-- To close the ring we equate those two counts.
def fits (r : Nat) : Nat → Nat → List Junction → Prop
  | i, j, [] => i = j
  | i, j, q::t => q.Fits r i ∧ fits r q.sent j t

theorem propagate {r i j : Nat} {qs : List Junction}
    (v : fits r i j qs) (l : losses qs < r) :
    i ≤ j ∧ (i = j →
      (i = 0 → ∀ q ∈ qs, q.designated) ∧ (0 < i → qs.length ≤ losses qs)) := by
  induction qs generalizing i with
  | nil =>
    change i = j at v
    simp [v, losses]
  | cons q t ih =>
    obtain ⟨first,tail⟩ := v
    change q.loss + losses t < r at l
    have m := Junction.mono first
    obtain ⟨n,step⟩ := ih tail (by omega)
    refine ⟨by omega, ?_⟩
    intro eq
    have h : i = q.sent := by omega
    obtain ⟨same,cost⟩ := Junction.equal first h (by omega)
    obtain ⟨allSame,allCost⟩ := step (by omega)
    constructor
    · intro z w mem
      rcases List.mem_cons.mp mem with rfl | later
      · exact same z
      · exact allSame (by omega) w later
    · intro pos
      have := allCost (by omega)
      rw [List.length_cons, losses]
      omega

/-- Main certificate. Even under relaxed cycle constraints, fewer than r
missed vertices on a ring of at least r junctions force every selected edge bit
to agree with the designated Hamiltonian cycle. Junction losses are
omitted from the budget, and only a capacity bound is used at each one. -/
theorem ring {r transfers : Nat} {qs : List Junction} (size : r ≤ qs.length)
    (cycle : fits r transfers transfers qs) (near : losses qs < r) :
    ∀ q ∈ qs, q.designated := by
  obtain ⟨same,cost⟩ := (propagate cycle near).2 rfl
  by_cases z : transfers = 0
  · exact same z
  · have := cost (by omega)
    omega

#print axioms Chain.splitEnd
#print axioms Half.ordinary
#print axioms Half.switched
#print axioms ring

end GKN
