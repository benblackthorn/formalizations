module

public import Cyc22EraseSplitOrbit

public section

/- Read integer-coded cyclotomic relations by all eleven Fourier
   samples. Equal folded coefficients, not zero augmentation, are
   deduced. This allows original diagonal correction spikes. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Trace
open scoped BigOperators Classical
open Polynomial
open Dyad

variable {q : ℂ}

theorem orth (hq : IsPrimitiveRoot q 22) (a : F) :
    (∑ c : F, chi q (c*a)) = if a = 0 then (11 : ℂ) else 0 := by
  by_cases z : a = 0
  · subst a
    simp [chi,show Fintype.card F = 11 from ZMod.card 11]
  rw [ite_eq_right z]
  have nz : chi q a - 1 ≠ 0 := by
    refine sub_ne_zero.mpr ?_
    intro bad
    have hw := chi_primitive hq z
    exact (show ¬ 11 ∣ 1 by decide) (hw.dvd_of_pow_eq_one 1 (by rw [pow_one,bad]))
  let p : F ≃ F := {
    toFun := fun c => c+1
    invFun := fun c => c-1
    left_inv := fun _ => by ring
    right_inv := fun _ => by ring }
  have same := Fintype.sum_equiv p (fun c => chi q ((c+1)*a))
    (fun c => chi q (c*a)) (fun _ => rfl)
  simp only [add_mul,one_mul,chi_add hq,← Finset.sum_mul] at same
  apply mul_right_cancel₀ nz
  rw [mul_sub,mul_one,same,sub_self,zero_mul]

variable {I : Type} [Fintype I]

/-- Integer-weighted character sum at the selected frequency. -/
@[expose] def cost (q : ℂ) (w : I → ℤ) (a : I → F) (c : F) :=
  ∑ i, (w i : ℂ) * chi q (c*a i)

/-- Total integer weight in the fibre over a specified residue. -/
@[expose] def fold (w : I → ℤ) (a : I → F) (t : F) := ∑ i, if a i = t then w i else 0

theorem all_nonzero (hq : IsPrimitiveRoot q 22) (w : I → ℤ) (a : I → F)
    (z : (∑ i, (w i : ℂ) * chi q (a i)) = 0) (c : F) (hc : c ≠ 0) :
    cost q w a c = 0 := by
  let P : ℤ[X] := ∑ i, C (w i) * X^(a i).val
  have h : aeval (q^12) P = 0 := by simpa [P,chi] using z
  have e := lift_zero hq hc P h
  unfold cost
  simp only [chi_mul hq]
  simpa [P] using e

theorem inverse (hq : IsPrimitiveRoot q 22) (w : I → ℤ) (a : I → F) (t : F) :
    (∑ c : F, cost q w a c * chi q (c*(-t))) = 11 * (fold w a t : ℂ) := by
  unfold cost
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  unfold fold
  rw [Int.cast_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = (w i : ℂ) * ∑ c : F, chi q (c*(a i - t)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      rw [mul_assoc,← chi_add hq,← mul_add,sub_eq_add_neg]
    _ = _ := by
      simp only [orth hq,sub_eq_zero]
      by_cases e : a i = t
      · simp [e,mul_comm]
      · simp [e]

theorem same_fold (hq : IsPrimitiveRoot q 22) (w : I → ℤ) (a : I → F)
    (z : (∑ i, (w i : ℂ) * chi q (a i)) = 0) (t : F) :
    fold w a t = fold w a 0 := by
  have eqn : (fold w a t : ℂ) = (fold w a 0 : ℂ) := by
    apply mul_left_cancel₀ (show (11 : ℂ) ≠ 0 by norm_num)
    rw [← inverse hq,← inverse hq]
    apply Finset.sum_congr rfl
    intro c _
    by_cases hc : c = 0
    · simp [hc]
    · rw [all_nonzero hq w a z c hc,zero_mul,zero_mul]
  exact Int.cast_injective eqn

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Trace
end
