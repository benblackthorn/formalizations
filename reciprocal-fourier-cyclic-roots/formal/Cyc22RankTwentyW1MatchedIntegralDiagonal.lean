module

public import Cyc22MatchedCyclotomic11ModTwo
public import Cyc22ActualSameRootTwoDirectionDichotomy
public import Cyc22RankTwentySingletonPrimeFourier

public section

/-! The concrete integral diagonal-removal receiver at the named same-q C22 root. Geometric
orthogonality is proved in the actual integral source before mapping to O/(2). The two masks
remain the literal C,B sets (no relabeling). The integral row-difference identities are still
hypotheses; no final overlap or rank contradiction. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton (fourierEval)

attribute [local instance] c22MatchedCyclotomic11Field
attribute [local instance] c22MatchedCyclotomic11CharZero
attribute [local instance] c22CanonicalElevenNonzero

/-- The eleven terms are integral. Equality is checked by injecting
them into the original characteristic-zero field, not by deducing
orthogonality from the quotient's characteristic. -/
theorem c22MatchedCyclotomic11_integralGenerator_geometric_sum
    (q : C22ProjectiveRoot) (v : ZMod 11) :
    (∑ y : ZMod 11, c22MatchedCyclotomic11IntegralGenerator q ^ (v * y).val) =
      if v = 0 then (11 : C22MatchedCyclotomic11Integers) else 0 := by
  classical
  let η := c22MatchedCyclotomic11IntegralGenerator q
  let ξ := c22MatchedCyclotomic11Generator
  let f := algebraMap C22MatchedCyclotomic11Integers C22MatchedCyclotomic11
  have hf : Function.Injective f :=
    NumberField.RingOfIntegers.coe_injective (K := C22MatchedCyclotomic11)
  have hξ : IsPrimitiveRoot ξ 11 := c22MatchedCyclotomic11Generator_isPrimitiveRoot q
  have hMap : f η = ξ := hξ.coe_toInteger
  let δ : ZMod 11 → C22MatchedCyclotomic11 := fun x => if x = 0 then 1 else 0
  have hOff (x : ZMod 11) (hx : x ≠ 0) : δ x = 0 := by simp only [δ, ite_eq_right hx]
  have hDelta : fourierEval ξ δ = fun _ => 1 := by
    funext y
    rw [c22_rank20_singleton_primeFourier_apply ξ δ 0 hOff y]
    simp only [δ, ite_true, ZMod.val_zero, mul_zero, pow_zero, mul_one]
  have hOne : fourierEval ξ (fun _ => 1) v =
      if v = 0 then (11 : C22MatchedCyclotomic11) else 0 := by
    have h := c22_fourierEval_positive_twice ξ hξ δ v
    rw [hDelta] at h
    by_cases hv : v = 0
    · subst v
      simpa only [δ, neg_zero, ite_true, mul_one] using h
    · simpa only [δ, ite_eq_right hv, ite_eq_right (neg_ne_zero.mpr hv), mul_zero] using h
  apply hf
  change f (∑ y : ZMod 11, η ^ (v * y).val) =
    f (if v = 0 then (11 : C22MatchedCyclotomic11Integers) else 0)
  calc
    _ = ∑ y : ZMod 11, ξ ^ (v * y).val := by simp only [map_sum, map_pow, hMap]
    _ = fourierEval ξ (fun _ => 1) v := by
      unfold fourierEval
      refine Finset.sum_congr rfl ?_
      intro y _
      rw [one_mul, ZMod.val_mul]
      simpa only [hξ.eq_orderOf] using pow_mod_orderOf ξ (v.val * y.val)
    _ = _ := by
      rw [hOne]
      by_cases hv : v = 0
      · simp only [ite_eq_left hv, map_ofNat]
      · simp only [ite_eq_right hv, map_zero]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
