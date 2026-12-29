module

public import Cyc22DigitsLabelCentralFlatVariance
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- A degree-≤4 scalar equation on five distinct keys. -/
theorem five_coeff {S : Keys} (hc : S.card = 5) (c : ℕ → F)
    (he : ∀ x ∈ S, (∑ i ∈ Finset.range 5, c i * x^i) = 0) :
    ∀ j < 5, c j = 0 := by
  let f : Polynomial F := ∑ i ∈ Finset.range 5, Polynomial.C (c i) * Polynomial.X^i
  have hd : f.natDegree ≤ 4 := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
    have h := Finset.mem_range.mp hi
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      ((Polynomial.natDegree_X_pow_le i).trans (by omega))
  have hz : f = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' f S ?_ (by omega)
    intro x hx
    simp only [f,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_pow,Polynomial.eval_X,he x hx]
  intro j hj
  have h := congrArg (fun p : Polynomial F => p.coeff j) hz
  simp only [f,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_zero] at h
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj)] at h
  · simpa only [ite_true] using h
  · intro i _ hi
    exact ite_eq_right (Ne.symm hi)

/-- For x^5 = p x² + q x + r at five different points, reduce
x^11 = x * (x^5)^2 twice. A nonconstant right side is impossible. -/
theorem fifth_rigid {S : Keys} (hc : S.card = 5) {p q r : F}
    (hk : ∀ x ∈ S, x^5 = p*x^2 + q*x + r) :
    p = 0 ∧ q = 0 := by
  let c : ℕ → F := fun
    | 0 => p^2*r
    | 1 => p^2*q + r^2 - 1
    | 2 => p^3 + 2*q*r
    | 3 => q^2 + 2*p*r
    | _ => 2*p*q
  have hz := five_coeff hc c (by
    intro x hx
    have h := hk x hx
    calc
      _ = p^2*(p*x^2 + q*x + r - x^5) + x * (p*x^2 + q*x + r)^2 - x := by
        simp only [Finset.sum_range_succ,Finset.sum_range_zero,c]
        ring
      _ = x^11 - x := by rw [← h]; ring
      _ = 0 := by rw [ZMod.pow_card,sub_self])
  have h₂ : p^3 + 2*q*r = 0 := hz 2 (by decide)
  have h₃ : q^2 + 2*p*r = 0 := hz 3 (by decide)
  have h₄ : 2*p*q = 0 := hz 4 (by decide)
  have h₀ : p = 0 := by
    by_contra hp
    have hq := (mul_eq_zero.mp h₄).resolve_left (mul_ne_zero (by decide) hp)
    rw [hq,mul_zero,zero_mul,add_zero] at h₂
    exact pow_ne_zero 3 hp h₂
  rw [h₀,mul_zero,zero_mul,add_zero] at h₃
  exact ⟨h₀,by by_contra h; exact pow_ne_zero 2 h h₃⟩

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
