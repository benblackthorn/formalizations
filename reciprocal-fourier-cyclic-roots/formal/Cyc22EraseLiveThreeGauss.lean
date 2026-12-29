module

import Cyc22EraseLiveArm
public import Cyc22EraseLiveThreeOpposite

public section

/- The 11 in the row equation cancels the pole at i=j, not its
   constant −1. The left view changes the sign inside χ. -/
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveTwo
  renaming chi_zero → axis_zero
open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Half
open scoped BigOperators Classical
open Split.Dyad Probe
open First (value)
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- Character sum over the selected keys at an oriented displacement. -/
@[expose] def summed (q : ℂ) (a : Bool) (M : Finset Axis) (j i : Axis) :=
  ∑ x ∈ M, chi q (hand a x * (i-j))

/-- Character modulation of one column by an oriented key. -/
@[expose] def column (q : ℂ) (a : Bool) (c : Axis) (f : Axis → ℂ) (i : Axis) :=
  chi q (hand a c*i)*f i

/-- Quadratic character matrix evaluated at a scaled oriented difference. -/
@[expose] def matrix (a : Bool) (d j i : Axis) := sign (hand a d*(i-j))

variable {q : ℂ} {a : Bool} {M : Finset Axis} {t s : Triad}

theorem button (hq : IsPrimitiveRoot q 22) (a : Bool) (M : Finset Axis) (j i : Axis) :
    value q (raw a M j i) = 2*summed q a M j i - (if i=j then 11 else 0) := by
  have e : value q (spot j i) = (if i=j then 1 else 0) := by
    by_cases h : i=j
    · simp [spot,h,single,axis_zero]
    simp [spot,h,First.value]
  have r :
      value q (collect M (fun x => spin (-(hand a j)*x) (ray (hand a x))) i) =
        summed q a M j i := by
    rw [collect,together]
    apply Finset.sum_congr rfl
    intro x _
    rw [spin,First.value_shift hq,ray,single,← chi_add hq]
    congr 1
    cases a <;> simp only [hand,ite_true,Bool.false_eq_true,ite_false] <;> ring
  have step (n : ℤ) (w : Form) : value q (mult n w i) = (n : ℂ) * value q (w i) :=
    scale q n (w i)
  simp only [raw,Pi.sub_apply,sub,step]
  change (↑(2:ℤ) : ℂ)*value q (collect M (fun x => spin (-(hand a j)*x) (ray (hand a x))) i)
    - (↑(11:ℤ) : ℂ)*value q (spot j i) = _
  rw [e,r]
  split <;> norm_num

theorem spun (hq : IsPrimitiveRoot q 22) (a : Bool) (c d j i : Axis) (nd : d ≠ 0) :
    chi q (hand a c*j) * value q (raw a (arc c d) j i) =
    ((matrix a d j i : ℂ) * tau q - 1) * chi q (hand a c*i) := by
  have inj : Function.Injective (fun x : Axis => c+d*x) := by
    intro x y h
    change c+d*x=c+d*y at h
    exact mul_left_cancel₀ nd (add_left_cancel h)
  have e : chi q (hand a c*j) * summed q a (arc c d) j i =
      (∑ x ∈ squares, chi q (hand a d*(i-j)*x)) * chi q (hand a c*i) := by
    rw [summed,arc,Finset.sum_image inj.injOn,Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [← chi_add hq,← chi_add hq]
    congr 1
    cases a <;> simp only [hand,ite_true,Bool.false_eq_true,ite_false] <;> ring
  have f : chi q (hand a c*j) * (if i=j then 11 else 0) =
      (hit0 (hand a d*(i-j)) : ℂ) * chi q (hand a c*i) := by
    have z : hand a d ≠ 0 := by cases a <;> simp [hand,nd]
    by_cases eq : i=j
    · subst i; simp [hit0,mul_comm]
    have nz := mul_ne_zero z (sub_ne_zero.mpr eq)
    simp [hit0,nz,eq]
  rw [button hq,mul_sub,mul_left_comm _ 2,e,f,matrix,← cost hq]
  ring

theorem on_three (hq : IsPrimitiveRoot q 22) (a : Bool) (c d j : Axis) (nd : d ≠ 0)
    {f : Axis → ℂ} (st : Separate t) (off : Off t f) :
    chi q (hand a c*j) * act q f (raw a (arc c d) j) =
    tau q * tr (matrix a d j t.1) (matrix a d j t.2.1) (matrix a d j t.2.2)
      (column q a c f t.1) (column q a c f t.2.1) (column q a c f t.2.2)
        - core q a f c := by
  rw [three q st off,mul_add,mul_add,← mul_assoc,spun hq a c d _ _ nd,
    ← mul_assoc (chi q _),spun hq a c d _ _ nd,← mul_assoc (chi q _),spun hq a c d _ _ nd]
  rw [core,← act_ray,three q st off]
  simp only [ray,single,tr,column]
  ring

theorem total (q : ℂ) (a : Bool) (c : Axis) {f : Axis → ℂ}
    (st : Separate t) (off : Off t f) :
    column q a c f t.1 + column q a c f t.2.1 + column q a c f t.2.2 = core q a f c := by
  rw [core,← act_ray,three q st off]
  simp only [column,ray,single]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Half
end
