module

public import Cyc22EraseSplitSpike

import Mathlib.Algebra.Field.ZMod

public section

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/- Scalar power sums only; no support table. The nontrivial
   characters of the multiplicative field through degree nine
   sum to zero, and degree ten sums to −1. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Quartic
open scoped BigOperators Classical
open Dyad
open Trace

theorem fermat : ∀ x : F, x^11 = x := by decide

theorem nine (k : ℕ) (pos : 0 < k) (top : k ≤ 9) : (∑ x : F, x^k) = 0 := by
  by_cases small : k ≤ 5
  · exact pow_sum k pos small
  have nz : (2:F) ≠ 0 := by decide
  have nx : (2:F)^k - 1 ≠ 0 := by
    have h : k=6 ∨ k=7 ∨ k=8 ∨ k=9 := by
      exact (show ∀ i : Fin 10, ¬ i.val ≤ 5 → i.val = 6 ∨ i.val = 7 ∨
        i.val = 8 ∨ i.val = 9 by decide)
        ⟨k,Nat.lt_succ_of_le top⟩ small
    rcases h with rfl | rfl | rfl | rfl <;> decide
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

theorem ten : (∑ x : F, x^10) = -1 := by
  have e : ∀ x : F, x^10 = 1 - (if x = 0 then 1 else 0) := by decide
  have card : Fintype.card F = 11 := ZMod.card 11
  simp only [e,Finset.sum_sub_distrib]
  simp [card,show (11:F) = 0 by decide]

theorem through (k : ℕ) (hk : k ≤ 16) :
    (∑ x : F, x^k) = if k = 10 then -1 else 0 := by
  by_cases h : k = 0
  · subst k
    have card : Fintype.card F = 11 := ZMod.card 11
    simp [card,show (11:F) = 0 by decide]
  by_cases t : k = 10
  · subst k; rw [ite_eq_left rfl]; exact ten
  rw [ite_eq_right t]
  by_cases lo : k ≤ 9
  · exact nine k (Nat.pos_of_ne_zero h) lo
  have above : 10 < k := lt_of_le_of_ne (Nat.lt_of_not_le lo) (Ne.symm t)
  have e (x : F) : x^k = x^(k-10) := by
    have step : 1+(k-11) = k-10 := by
      linarith only [Nat.sub_add_cancel above,Nat.sub_add_cancel above.le]
    calc
      _ = x^11 * x^(k-11) := by rw [← pow_add,show 11+(k-11) = k by exact Nat.add_sub_of_le above]
      _ = x^1 * x^(k-11) := by rw [fermat,pow_one]
      _ = x^(k-10) := by rw [← pow_add,step]
  exact (Finset.sum_congr rfl (fun x _ => e x)).trans
    (nine (k-10) (Nat.sub_pos_of_lt above) (by linarith only [Nat.sub_add_cancel above.le,hk]))

theorem code_nine {q : ℂ} {k : ℕ} {x y : ℂ} {d e : F}
    (u : Code q k x d) (v : Code q k y e) (hq : IsPrimitiveRoot q 22)
    (pos : 0 < k) (small : k ≤ 9) (eqn : x = y) : d = e := by
  obtain ⟨w,a,b⟩ := u.sub v
  have z := a.trans (sub_eq_zero.mpr eqn)
  exact sub_eq_zero.mp (b.symm.trans (against hq w id z (fun t => t^k) (nine k pos small)))

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Quartic
end
