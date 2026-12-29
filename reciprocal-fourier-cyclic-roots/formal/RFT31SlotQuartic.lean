module

public import RFT31CircleLinear
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.BigOperators

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.AnchorSlot

open Polynomial

variable {f : ℂ → ℂ} {c ξ : ℂ}

theorem quartic (hf : band 5 2 f) (hξ : ξ ≠ 0) (he : f ξ ≠ c) :
    ∃ P : ℂ[X], P ≠ 0 ∧ P.natDegree ≤ 4 ∧
      ∀ t : ℂ, t ≠ 0 → P.eval t = t^2 * (f t - c) := by
  obtain ⟨d, hd⟩ := add hf (constant (by decide : 2 < 5) (-c))
  let P : ℂ[X] := ∑ j : ZMod 5, X ^ j.val * C (d j)
  have hv (t : ℂ) (ht : t ≠ 0) : P.eval t = t^2 * (f t - c) := by
    simpa only [P, eval_finsetSum, eval_mul, eval_pow, eval_X, eval_C, sub_eq_add_neg]
      using hd t ht
  refine ⟨P, ?_, ?_, hv⟩
  · intro hz
    have h := hv ξ hξ
    rw [hz, eval_zero] at h
    exact mul_ne_zero (pow_ne_zero 2 hξ) (sub_ne_zero.mpr he) h.symm
  · unfold P
    apply natDegree_sum_le_of_forall_le
    intro j _
    apply natDegree_mul_le.trans
    rw [natDegree_X_pow, natDegree_C, add_zero]
    have := j.val_lt
    omega

theorem finite_level (hf : band 5 2 f) (hξ : ξ ≠ 0) (he : f ξ ≠ c) :
    Set.Finite {t : ℂ | t ≠ 0 ∧ f t = c} := by
  obtain ⟨P, hp, _, hv⟩ := quartic hf hξ he
  apply (finite_setOfPred_isRoot hp).subset
  rintro t ⟨ht, hc⟩
  change P.eval t = 0
  rw [hv t ht, hc, sub_self, mul_zero]

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.AnchorSlot
