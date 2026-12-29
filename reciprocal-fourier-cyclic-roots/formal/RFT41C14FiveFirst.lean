module

public import RFT41C14FiveFar

public section

/- Count only the literal (3,2) against (t-1,1) profiles and, at t=5, their disjoint transposes.
No asserted zero on the distinct (4,1) against (3,3) profile at t=6. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Five
open RF.T41.Cyclic RF.T41.Fourteen.Newton RF.T41.Fourteen.Newton.CRT
open RF.T41.Fourteen.Rows.Four
open scoped Classical

variable {q : ℂ} {t : ℕ}

/-- Rank defect restricted to the chosen triple and wing types. -/
@[expose] def cell (q : ℂ) (t : ℕ) (r e : Bool) (U V : Side) : ℤ :=
  if Triple r U ∧ Wing t e V then (defect (actual q) (U,V) : ℤ) else 0

theorem separate_cell (hq : IsPrimitiveRoot q 14) (ht : 5 ≤ t)
    (r e : Bool) (U V : Side) :
    cell q t r e U V = insideTag r U * wide t e V + special r U * remote t e V := by
  by_cases a : Triple r U
  · by_cases b : Wing t e V
    · have d : defect (actual q) (U,V) =
          if Inside r U ∨ Outer r U ∧ Away e V then 1 else 0 := by
        change min U.card V.card-actual q (U,V) = _
        rw [five_card a,b.1,min_eq_left ht,
          RF.T41.Fourteen.Rows.Five.literal_rank hq ht a b]
        split_ifs <;> rfl
      by_cases h : Inside r U
      · have no : ¬ Outer r U := fun o => exclusive
          (Y:=keys U (!r)) (by rw [keys_card,a.2]) o h
        simp [cell,insideTag,wide,special,remote,tag,a,b,h,no,d]
      · by_cases w : Outer r U <;> by_cases l : Away e V <;>
          simp [cell,insideTag,wide,special,remote,tag,a,b,h,w,l,d]
    · simp [cell,insideTag,wide,special,remote,tag,b]
  · simp [cell,insideTag,wide,special,remote,tag,a]

theorem cell_sum (hq : IsPrimitiveRoot q 14) (ht : 5 ≤ t) (r e : Bool) :
    (∑ p : Masks, cell q t r e p.1 p.2) =
      105 * (((7 : ℕ).choose (t-1) : ℤ)*7) + 42 * (if t=5 then 14 else 0) := by
  simp_rw [separate_cell hq ht]
  rw [Finset.sum_add_distrib,outer_sum (insideTag r) (wide t e),
    outer_sum (special r) (remote t e),inner_count,special_at,
    wide_count (show 4 ≤ t by omega),remote_count]

/-- Sum of the four parity choices for the triple and wing. -/
@[expose] def stage (q : ℂ) (t : ℕ) (U V : Side) :=
  cell q t false false U V + cell q t false true U V +
  cell q t true false U V + cell q t true true U V

/-- Five labels with exactly three in one parity layer. -/
@[expose] def leading (U : Side) : Prop :=
  U.card=5 ∧ (width U false=3 ∨ width U true=3)
/-- Mask of the prescribed size with one label in a parity layer. -/
@[expose] def trailing (t : ℕ) (V : Side) : Prop :=
  V.card=t ∧ (width V false=1 ∨ width V true=1)

theorem stage_at (q : ℂ) (ht : 5 ≤ t) (U V : Side) :
    stage q t U V = if leading U ∧ trailing t V then
      (defect (actual q) (U,V) : ℤ) else 0 := by
  have s := width_sum U false
  have r := width_sum V false
  change width U false + width U true = U.card at s
  change width V false + width V true = V.card at r
  unfold stage cell Triple Wing leading trailing
  simp only [show (!true)=false from rfl,show (!false)=true from rfl]
  split_ifs <;> omega

/-- Count of the four oriented stages including the size-five correction. -/
@[expose] def stageMass (t : ℕ) : ℤ :=
  4*(105*(((7 : ℕ).choose (t-1) : ℤ)*7) + 42*(if t=5 then 14 else 0))

theorem stage_sum (hq : IsPrimitiveRoot q 14) (ht : 5 ≤ t) :
    (∑ p : Masks, stage q t p.1 p.2)=stageMass t := by
  unfold stage stageMass
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    cell_sum hq ht,cell_sum hq ht,cell_sum hq ht,cell_sum hq ht]
  ring

/-- Stage contribution with the reversed stage added at equal widths. -/
@[expose] def firstCase (q : ℂ) (t : ℕ) (U V : Side) :=
  stage q t U V + if t=5 then stage q 5 V U else 0

theorem first_at (q : ℂ) (ht : 5 ≤ t) (U V : Side) :
    firstCase q t U V =
      if (leading U ∧ trailing t V) ∨ (t=5 ∧ leading V ∧ trailing 5 U)
      then (defect (actual q) (U,V) : ℤ) else 0 := by
  have s := width_sum U false
  change width U false + width U true = U.card at s
  have rev : defect (actual q) (V,U)=defect (actual q) (U,V) := by
    change min V.card U.card-actual q (V,U)=min U.card V.card-actual q (U,V)
    rw [actual_swap,min_comm]
  rw [firstCase,stage_at q ht,stage_at q (le_refl 5),rev]
  unfold leading trailing
  split_ifs <;> omega

private theorem reverse_square (hq : IsPrimitiveRoot q 14) :
    (∑ p : Masks, stage q 5 p.2 p.1)=stageMass 5 := by
  rw [← stage_sum hq (le_refl 5),Fintype.sum_prod_type,Fintype.sum_prod_type,
    Finset.sum_comm]

theorem first_sum (hq : IsPrimitiveRoot q 14) (ht : 5 ≤ t) :
    (∑ p : Masks, firstCase q t p.1 p.2)=stageMass t + if t=5 then stageMass 5 else 0 := by
  unfold firstCase
  rw [Finset.sum_add_distrib,stage_sum hq ht]
  by_cases e : t=5
  · simp only [ite_eq_left e,reverse_square hq]
  · simp [e]

end RF.T41.Fourteen.Rows.Five
