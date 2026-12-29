module

public import Cyc22DigitsLabelLeading
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Data.Nat.Prime.Factorial

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.C2pNewton
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Digits.Tie

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {n : ℕ}

/-- Polynomial in the falling factorial basis with factorial denominators. -/
@[expose] def poly (c : Fin n → F) : Polynomial F :=
  ∑ i, (c i / (i.val.factorial : F)) • descPochhammer F i.val

theorem small (c : Fin n → F) : (poly c).degree < (n : WithBot ℕ) := by
  rw [← Polynomial.mem_degreeLT,poly]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  rw [Polynomial.mem_degreeLT]
  apply lt_of_le_of_lt Polynomial.degree_le_natDegree
  rw [descPochhammer_natDegree]
  exact WithBot.coe_lt_coe.mpr i.isLt

theorem value (hn : n ≤ 11) (c : Fin n → F) (v : ℕ) :
    (poly c).eval (v : F) = ∑ i, c i * (v.choose i.val : F) := by
  rw [poly,Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hf : (i.val.factorial : F) ≠ 0 := by
    rw [ne_eq,CharP.cast_eq_zero_iff F 11,Nat.Prime.dvd_factorial primeFact.out]
    exact not_le.mpr (lt_of_lt_of_le i.isLt hn)
  rw [Polynomial.eval_smul,smul_eq_mul,descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,← mul_assoc,div_mul_cancel₀ _ hf]

/-- The triangular coefficient readback also works for n=0. -/
theorem recover (hn : n ≤ 11) {c : Fin n → F} (h : poly c = 0) :
    ∀ i, c i = 0 := by
  have H : ∀ k (hk : k < n), c ⟨k,hk⟩ = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      have hv := value hn c k
      rw [h,Polynomial.eval_zero] at hv
      have hs : (∑ i : Fin n, c i * (k.choose i.val : F)) = c ⟨k,hk⟩ := by
        rw [Finset.sum_eq_single (⟨k,hk⟩ : Fin n)]
        · simp
        · intro i _ hi
          have he : i.val ≠ k := fun hg => hi (Fin.ext hg)
          rcases lt_or_gt_of_ne he with hg|hg
          · rw [show c i = 0 from ih i.val hg i.isLt,zero_mul]
          · rw [Nat.choose_eq_zero_of_lt hg,Nat.cast_zero,mul_zero]
        · exact fun hm => False.elim (hm (Finset.mem_univ _))
      exact hs.symm.trans hv.symm
  exact fun i => H i.val i.isLt

end C22Digits.Tie

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
