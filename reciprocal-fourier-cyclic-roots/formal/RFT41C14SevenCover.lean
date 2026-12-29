module

public import RFT41C14SevenLone

public section

/- Every mixed width-seven mask cell reduces to its four oriented unequal-profile windows. Equal
profiles drop out by the actual sorted-rank inequality. No extra midpoint factor. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Seven
open RF.T41.Cyclic RF.T41.Fourteen.Newton RF.T41.Fourteen.Newton.CRT
open RF.T41.Fourteen.Rows.Four RF.T41.Fourteen.Rows.Five RF.T41.Fourteen.Rows.Capacity
open scoped Classical

variable {q : ℂ} {U V : Side} {r k : Bool} {X Y M N : Finset I}

/-- Seven labels with the prescribed smaller layer size. -/
@[expose] def Shape (j : ℕ) (U : Side) := U.card=7 ∧ small U=j
/-- Smaller layer sizes two or three against one in two seven-element masks. -/
@[expose] def Outside (U V : Side) := (Shape 2 U ∨ Shape 3 U) ∧ Shape 1 V
/-- Seven-element masks with smaller layer sizes three and two. -/
@[expose] def Between (U V : Side) := Shape 3 U ∧ Shape 2 V

/-- Defect restricted to the case with a singleton layer opposite two or three positions. -/
@[expose] def singleCell (q : ℂ) (U V : Side) : ℤ :=
  if Outside U V then (defect (actual q) (U,V):ℤ) else 0

/-- Defect restricted to smaller layers of sizes three and two. -/
@[expose] def midCell (q : ℂ) (U V : Side) : ℤ :=
  if Between U V then (defect (actual q) (U,V):ℤ) else 0

theorem shape_one (V : Side) : Shape 1 V ↔ Wing 7 false V ∨ Wing 7 true V := by
  have f := width_eq V
  unfold Shape small Wing
  simp only [show (!true)=false from rfl,show (!false)=true from rfl]
  omega

theorem mixed_iff (U : Side) : ¬OneResidue 2 U ↔ 0<small U := by
  have e := width_eq U
  unfold small
  constructor
  · intro n
    have a := mixed_width n false
    have b := mixed_width n true
    omega
  · intro pos h
    obtain ⟨i,hi⟩ := pure_bit h
    have f := width_of_bit hi
    cases i <;> omega

private theorem width_bounds (U : Side) :
    large U+small U=U.card ∧ 2*small U ≤ U.card := by
  have e := width_eq U
  unfold large small
  omega

/-- Cell-level partition. A reverse window uses the *same* primitive q
and the literal transposed physical matrix. -/
theorem cell_coverage (hq : IsPrimitiveRoot q 14) (U V : Side) :
    mixedCell q 7 7 (U,V) =
      singleCell q U V + singleCell q V U + midCell q U V + midCell q V U := by
  have a := width_bounds U
  have b := width_bounds V
  have lo := sorted_rank hq U V
  change min (large U) (large V)+min (small U) (small V) ≤ actual q (U,V) at lo
  have rev : defect (actual q) (V,U)=defect (actual q) (U,V) := by
    change min V.card U.card-actual q (V,U)=min U.card V.card-actual q (U,V)
    rw [actual_swap,min_comm]
  have same : U.card≠7 ∨ V.card≠7 ∨ small U≠small V ∨ defect (actual q) (U,V)=0 := by
    change U.card≠7 ∨ V.card≠7 ∨ small U≠small V ∨
      min U.card V.card-actual q (U,V)=0
    omega
  unfold mixedCell singleCell midCell
  simp only [rev,mixed_iff,Outside,Between,Shape]
  split_ifs <;> omega

/-- Sum over ordered pairs of masks. -/
@[expose] def directed (q : ℂ) (f : ℂ → Side → Side → ℤ) : ℤ :=
  ∑ p : Masks, f q p.1 p.2

theorem double_orientation (q : ℂ) (f : ℂ → Side → Side → ℤ) :
    (∑ p : Masks, f q p.2 p.1)=directed q f := by
  rw [directed,Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.sum_comm]

theorem mixed_identity (hq : IsPrimitiveRoot q 14) :
    mixed q 7 7=2*(directed q singleCell+directed q midCell) := by
  calc
    _ = ∑ p : Masks, (singleCell q p.1 p.2 + singleCell q p.2 p.1 +
        midCell q p.1 p.2 + midCell q p.2 p.1) := by
      refine Finset.sum_congr rfl ?_
      rintro ⟨U,V⟩ _
      exact cell_coverage hq U V
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
        double_orientation q singleCell,double_orientation q midCell]
      unfold directed
      ring

end RF.T41.Fourteen.Rows.Seven
