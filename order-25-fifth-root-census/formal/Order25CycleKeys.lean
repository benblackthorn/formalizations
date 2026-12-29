module

public import Order25RowCounts
import Mathlib.Algebra.Field.ZMod

/-! Identify assignments on the cycles with fixed label assignments on the five fibres. -/

public section

namespace Order25.RowIncidence.Geometry.Cycles
attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

/-- Relative coordinates are measured from the actual affine fixed key c. -/
structure Chart (ι : Type) where
  /-- The factor multiplying displacements from the center, chosen from two, three and four. -/
  q : F
  slope : q=4 ∨ q=2 ∨ q=3
  /-- The orbit index of a displacement under repeated multiplication by q. -/
  slot : F → ι
  /-- A displacement chosen to represent each orbit. -/
  repr : ι → F
  section_slot : ∀ i, slot (repr i) = i
  preserved : ∀ x, slot (q*x) = slot x
  orbit : ∀ x, let y := repr (slot x);
              x = y ∨ x = q*y ∨ x = q*(q*y) ∨ x = q*(q*(q*y))

/-- Negation partitions the field into zero and the two pairs of opposite nonzero elements. -/
@[expose]
def half : Chart (Fin 3) where
  q := 4
  slope := Or.inl rfl
  slot x := if x=0 then 0 else if x=1 ∨ x=4 then 1 else 2
  repr i := if i=0 then 0 else if i=1 then 1 else 2
  section_slot := by decide
  preserved := by decide
  orbit := by decide

/-- Multiplication by two or three has two orbits, zero and the four nonzero field elements. -/
@[expose]
def fourth (u : F) (h : u=2 ∨ u=3) : Chart (Fin 2) where
  q := u
  slope := Or.inr h
  slot x := if x=0 then 0 else 1
  repr i := if i=0 then 0 else 1
  section_slot := by decide
  preserved := by rcases h with e|e <;> subst u <;> decide
  orbit := by rcases h with e|e <;> subst u <;> decide

/-- The orbit chart for doubling with representatives zero and one. -/
@[expose]
def double : Chart (Fin 2) := fourth 2 (Or.inl rfl)
/-- The orbit chart for tripling with representatives zero and one. -/
@[expose]
def triple : Chart (Fin 2) := fourth 3 (Or.inr rfl)

variable {ι : Type} (T : Chart ι) (c : F)

/-- Dilate the fibre coordinate about the center c by the slope of the chart. -/
@[expose]
def step (k : F) : F := c + T.q * (k-c)
/-- Find the cycle containing k by applying the chart to k − c. -/
def atSlot (k : F) : ι := T.slot (k-c)
/-- Translate the representative of cycle j by the chosen center. -/
def atKey (j : ι) : F := c + T.repr j

/-- The fixed point e/(1 − q) of the affine map k ↦ qk + e. -/
def centre (e : F) : F := (1 - T.q)⁻¹ * e

theorem fixed_key : step T c c = c := by unfold step; ring

theorem affine (e k : F) : step T (centre T e) k = T.q*k+e := by
  have ne : 1-T.q ≠ 0 := (by decide :
    ∀ q : F, q=4 ∨ q=2 ∨ q=3 → 1-q ≠ 0) T.q T.slope
  calc
    _ = T.q*k + (1-T.q)*centre T e := by unfold step; ring
    _ = _ := by unfold centre; rw [← mul_assoc, mul_inv_cancel₀ ne,one_mul]

theorem index_repr (j : ι) : atSlot T c (atKey T c j) = j := by
  unfold atSlot atKey
  rw [add_sub_cancel_left,T.section_slot]

theorem index_step (k : F) : atSlot T c (step T c k) = atSlot T c k := by
  unfold atSlot step
  rw [add_sub_cancel_left,T.preserved]

private theorem relative :
    ∀ q x : F, q=4 ∨ q=2 ∨ q=3 →
      q*(q*(q*(q*x)))=x ∧ x + q*x + q*(q*x) + q*(q*(q*x)) = 0 := by decide

theorem period (k : F) :
    step T c (step T c (step T c (step T c k))) = k := by
  simp only [step,add_sub_cancel_left,(relative T.q (k-c) T.slope).1]; ring

theorem key_sum (k : F) :
    k + step T c k + step T c (step T c k) +
      step T c (step T c (step T c k)) = 4*c := by
  let x := k-c
  have e := (relative T.q x T.slope).2
  simp only [step,add_sub_cancel_left]
  calc
    _ = 4*c + (x + T.q*x + T.q*(T.q*x) + T.q*(T.q*(T.q*x))) := by unfold x; ring
    _ = _ := by rw [e,add_zero]

variable {X : Type}

/-- Give each fibre the value assigned to its cycle. -/
@[expose]
def expand (l : ι → X) (k : F) := l (atSlot T c k)

theorem expand_step (l : ι → X) (k : F) :
    expand T c l (step T c k) = expand T c l k := by
  unfold expand
  rw [index_step]

theorem recover (d : F → X) (fixed : ∀ k, d (step T c k) = d k) :
    expand T c (fun j => d (atKey T c j)) = d := by
  have move (x : F) : d (c + T.q*x) = d (c+x) := by
    simpa only [step,add_sub_cancel_left] using fixed (c+x)
  funext k
  let x := k-c
  let y := T.repr (T.slot x)
  change d (c+y) = d k
  calc
    _ = d (c+x) := by
      have h : x = y ∨ x = T.q*y ∨ x = T.q*(T.q*y) ∨ x = T.q*(T.q*(T.q*y)) := T.orbit x
      rcases h with h|h|h|h
      · exact congrArg (fun t => d (c+t)) h.symm
      · exact (move y).symm.trans (congrArg (fun t => d (c+t)) h.symm)
      · exact ((move (T.q*y)).trans (move y)).symm.trans
          (congrArg (fun t => d (c+t)) h.symm)
      · exact ((move (T.q*(T.q*y))).trans ((move (T.q*y)).trans (move y))).symm.trans
          (congrArg (fun t => d (c+t)) h.symm)
    _ = _ := congrArg d (show c+x = k by unfold x; ring)

/-- Direction assignments constant on each cycle of the centered dilation. -/
abbrev FixedLabels := {L : Labels // ∀ k, L (step T c k) = L k}

/-- Labelling the cycles is equivalent to labelling all fibres invariantly under dilation. -/
@[expose]
def layouts : (ι → Line) ≃ FixedLabels T c where
  toFun l := ⟨expand T c l, expand_step T c l⟩
  invFun L j := L.val (atKey T c j)
  left_inv l := by funext j; simp only [expand,index_repr]
  right_inv L := Subtype.ext (recover T c L.val L.property)

end Order25.RowIncidence.Geometry.Cycles
