module

public import Cyc22EraseSplitTrace
import Mathlib.Algebra.Field.ZMod

public section

/- Common integer moment transfer. Instead of truncating a local
   cyclotomic series, take the exactly equal folded coefficients
   and pair them with zero-sum functions on F_11. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Trace
open scoped BigOperators Classical
open Dyad

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

variable {q : ℂ} {I : Type} [Fintype I]

theorem pow_sum (k : ℕ) (pos : 0 < k) (small : k ≤ 5) :
    (∑ t : F, t^k) = 0 := by
  have nz : (2 : F) ≠ 0 := by decide
  have nx : (2 : F)^k - 1 ≠ 0 := by
    have small_k : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by
      exact (show ∀ i : Fin 6, 0 < i.val → i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨
        i.val = 4 ∨ i.val = 5 by decide)
        ⟨k,Nat.lt_succ_of_le small⟩ pos
    rcases small_k with rfl | rfl | rfl | rfl | rfl <;> decide
  let p : F ≃ F := {
    toFun := fun a => a * 2
    invFun := fun a => a / 2
    left_inv := by
      intro a
      apply mul_right_cancel₀ nz
      exact div_mul_cancel₀ _ nz
    right_inv := fun a => div_mul_cancel₀ a nz }
  have eqn := Fintype.sum_equiv p (fun a => (a*2)^k) (fun a => a^k) (fun _ => rfl)
  simp only [mul_pow,← Finset.sum_mul] at eqn
  apply mul_right_cancel₀ nx
  rw [mul_sub,mul_one,eqn,sub_self,zero_mul]

theorem against (hq : IsPrimitiveRoot q 22) (w : I → ℤ) (a : I → F)
    (z : (∑ i, (w i : ℂ) * chi q (a i)) = 0)
    (g : F → F) (balance : (∑ t, g t) = 0) :
    (∑ i, (w i : F) * g (a i)) = 0 := by
  calc
    _ = ∑ t, (fold w a t : F) * g t := by
      unfold fold
      simp only [Int.cast_sum,Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      symm
      rw [Finset.sum_eq_single (a i)]
      · simp
      · intro t _ h
        simp [Ne.symm h]
      · simp
    _ = ∑ t, (fold w a 0 : F) * g t := by
      apply Finset.sum_congr rfl
      intro t _
      rw [same_fold hq w a z t]
    _ = 0 := by rw [← Finset.mul_sum,balance,mul_zero]

theorem moment (hq : IsPrimitiveRoot q 22) (w : I → ℤ) (a : I → F)
    (z : (∑ i, (w i : ℂ) * chi q (a i)) = 0)
    (k : ℕ) (pos : 0 < k) (small : k ≤ 5) :
    (∑ i, (w i : F) * (a i)^k) = 0 :=
  against hq w a z (fun t => t^k) (pow_sum k pos small)

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Trace
end
