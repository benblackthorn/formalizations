module

public import ConductorDescent.Applications.RefinementSystems
public import ConductorDescent.Applications.DigitProjection

/-!
# The linear constraints on signed masks

Each projection is the earlier digit projection with a sign
dictated by its own orientation. An extra diagonal block
forces zeros outside the permitted support.
-/

public section

namespace ConductorDescent.Refinement

open Motion

open DigitCheck

/-- Read the sign bit for this one orientation. -/
@[expose]
def adapted (B : Batch) (a : Bool) : Batch :=
  ⟨B.width, B.row, fun i => adjust (B.code i) a⟩

/-- Positions outside the selected support. -/
@[expose]
def excluded (B : Batch) (j : ℕ) : ℕ :=
  let b := decide (29 ≤ j)
  moving B b (j % 29) ^^^ bits B.width (fun i => which (B.code i) b)

/-- Force one coordinate outside the chosen support to vanish. -/
@[expose]
def vanishing (B : Batch) (j : ℕ) : Lanes :=
  mark ((excluded B j &&& DigitCheck.mask B.width) <<< (j * B.width))

/-- The 28 projected equations and 58 support equations. -/
@[expose]
def rows (B : Batch) (i : ℕ) : Lanes :=
  if i < 14 then projectionRow (adapted B false) false i
  else if i < 28 then projectionRow (adapted B true) true (i - 14)
  else vanishing B (i - 28)

variable {B : Batch} {p i j : ℕ} {u v : ResidueWord}

theorem excluded_bit (hp : p < B.width) (j : ℕ) :
    (excluded B j).testBit p = missing (B.row p) (B.code p) j := by
  by_cases h : 29 ≤ j <;> simp [excluded, moving, missing, h, bits_at hp, OddCatalog.small_eq]

theorem System.squares (h : System (B.row p) (B.code p) u v) (hp : p < B.width)
    (hj : j < 58) :
    (join u v j) ^ 2 = if (excluded B j).testBit p then 0 else 1 := by
  rw [excluded_bit hp, h.support j hj]

private theorem diagonal (hp : p < B.width) :
    coeff B.width p i (vanishing B j) =
      if j = i ∧ (excluded B j).testBit p then 1 else 0 := by
  rw [vanishing, coeff, at_mark, Nat.testBit_shiftLeft]
  rcases lt_trichotomy i j with h | rfl | h
  · have hl := Nat.mul_le_mul_right B.width h
    rw [Nat.succ_mul] at hl
    simp [h.ne', show ¬j * B.width ≤ i * B.width + p by omega]
  · simp [Nat.testBit_and, mask_bit hp]
  have hl := Nat.mul_le_mul_right B.width h
  rw [Nat.succ_mul] at hl
  simp [h.ne, DigitCheck.mask,
    show ¬i * B.width + p - j * B.width < B.width by omega]

private theorem off_score (h : System (B.row p) (B.code p) u v) (hp : p < B.width)
    (hj : j < 58) : score B.width p 58 (vanishing B j) (join u v) = 0 := by
  have hs := h.squares hp hj
  rw [score]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [diagonal hp]
  split
  · rename_i he
    obtain ⟨rfl, hg⟩ := he
    rw [ite_eq_left hg] at hs
    rw [show join u v j = 0 from
      (by decide : ∀ z : ZMod 5, z ^ 2 = 0 → z = 0) _ hs, mul_zero]
  rw [zero_mul]

private theorem projected (h : System (B.row p) (B.code p) u v) (hp : p < B.width)
    (a : Bool) (t : ℕ) :
    score B.width p 58 (projectionRow (adapted B a) a t) (join u v) = 0 := by
  have hx := congrFun (h.equations a) (time t)
  rw [projected_form, ← time_sum, ← time_sum] at hx
  have ha : p < (adapted B a).width := hp
  change score (adapted B a).width p 58 _ _ = _
  rw [projectionRow, score_pair ha]
  refine Eq.trans (congrArg₂ (· + ·) ?_ ?_) hx
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [primary, at_select, reversed, bits_at ha, at_transform ha, at_transform ha,
      time_add, time_sub (Finset.mem_range.mp hi)]
    rfl
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [secondary, at_minus, at_transform ha, time_sub (Finset.mem_range.mp hi)]
  rfl

theorem System.linear (h : System (B.row p) (B.code p) u v) (hp : p < B.width) :
    Satisfies B.width p 58 86 (rows B) (join u v) := by
  intro i hi
  rw [rows]
  split
  · exact projected h hp _ _
  split
  · exact projected h hp _ _
  exact off_score h hp (by omega)

end ConductorDescent.Refinement
