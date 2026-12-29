module

public import Cyc22RankTwentyW1MatchedIntegralDiagonal

public section

/-! The nonzero slope in the literal C22 one-overlap chart keeps the same primitive
eleventh-root family. This supplies the integral unit, integral geometric sum, and
characteristic-zero image at the actual powered root. The mod-two reduction is only from the
named ring of integers. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

attribute [local instance] c22MatchedCyclotomic11Field
attribute [local instance] c22MatchedCyclotomic11CharZero
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- Complex embedding of the integral coefficients through the matched cyclotomic field. -/
def c22RankTwentyW1IntegralEmbedding (q : C22ProjectiveRoot) :
    C22MatchedCyclotomic11Integers →+* ℂ :=
  (c22MatchedCyclotomic11Embedding q).toRingHom.comp
    (algebraMap C22MatchedCyclotomic11Integers C22MatchedCyclotomic11)

private theorem c22_w1_integralRoot_inclusion (q : C22ProjectiveRoot) :
    algebraMap C22MatchedCyclotomic11Integers C22MatchedCyclotomic11
      (c22MatchedCyclotomic11IntegralGenerator q) = c22MatchedCyclotomic11Generator :=
  (c22MatchedCyclotomic11Generator_isPrimitiveRoot q).coe_toInteger

private theorem c22_w1_integralRoot_isPrimitiveRoot (q : C22ProjectiveRoot) :
    IsPrimitiveRoot (c22MatchedCyclotomic11IntegralGenerator q) 11 := by
  let f := algebraMap C22MatchedCyclotomic11Integers C22MatchedCyclotomic11
  have hf : Function.Injective f :=
    NumberField.RingOfIntegers.coe_injective (K := C22MatchedCyclotomic11)
  have h : IsPrimitiveRoot (f (c22MatchedCyclotomic11IntegralGenerator q)) 11 := by
    change IsPrimitiveRoot
      (algebraMap C22MatchedCyclotomic11Integers C22MatchedCyclotomic11
        (c22MatchedCyclotomic11IntegralGenerator q)) 11
    rw [c22_w1_integralRoot_inclusion q]
    exact c22MatchedCyclotomic11Generator_isPrimitiveRoot q
  exact h.of_map_of_injective hf

theorem c22_rankTwenty_w1_integralEmbedding_power (q : C22ProjectiveRoot) (t : ZMod 11) :
    c22RankTwentyW1IntegralEmbedding q (c22MatchedCyclotomic11IntegralGenerator q ^ t.val) =
      c22ActualCRTPrimeRoot q ^ t.val := by
  change (c22MatchedCyclotomic11Embedding q)
    ((algebraMap C22MatchedCyclotomic11Integers C22MatchedCyclotomic11)
      (c22MatchedCyclotomic11IntegralGenerator q ^ t.val)) = _
  rw [map_pow, c22_w1_integralRoot_inclusion q, map_pow,
    c22MatchedCyclotomic11Embedding_generator]

private theorem c22_w1_scale_coprime (t : ZMod 11) (ht : t ≠ 0) :
    t.val.Coprime 11 := by
  have hVal : t.val ≠ 0 := fun h => ht ((ZMod.val_eq_zero t).mp h)
  have hNo : ¬ (11 : ℕ) ∣ t.val := fun h =>
    (not_le_of_gt (ZMod.val_lt t)) (Nat.le_of_dvd (Nat.pos_of_ne_zero hVal) h)
  exact (Nat.prime_eleven.coprime_iff_not_dvd.mpr hNo).symm

theorem c22_rankTwenty_w1_power_integral_isPrimitiveRoot
    (q : C22ProjectiveRoot) (t : ZMod 11) (ht : t ≠ 0) :
    IsPrimitiveRoot (c22MatchedCyclotomic11IntegralGenerator q ^ t.val) 11 :=
  (c22_w1_integralRoot_isPrimitiveRoot q).pow_of_coprime t.val (c22_w1_scale_coprime t ht)

theorem c22_rankTwenty_w1_power_actual_isPrimitiveRoot
    (q : C22ProjectiveRoot) (t : ZMod 11) (ht : t ≠ 0) :
    IsPrimitiveRoot (c22ActualCRTPrimeRoot q ^ t.val) 11 :=
  (c22ActualCRTPrimeRoot_isPrimitiveRoot q).pow_of_coprime t.val (c22_w1_scale_coprime t ht)

private theorem c22_w1_integral_power_mul (q : C22ProjectiveRoot) (t v : ZMod 11) :
    (c22MatchedCyclotomic11IntegralGenerator q ^ t.val) ^ v.val =
      c22MatchedCyclotomic11IntegralGenerator q ^ (t*v).val := by
  let η := c22MatchedCyclotomic11IntegralGenerator q
  have hη : IsPrimitiveRoot η 11 := c22_w1_integralRoot_isPrimitiveRoot q
  change (η ^ t.val) ^ v.val = η ^ (t*v).val
  rw [← pow_mul, ZMod.val_mul]
  simpa only [hη.eq_orderOf] using (pow_mod_orderOf η (t.val*v.val)).symm

theorem c22_rankTwenty_w1_power_integral_geometric_sum
    (q : C22ProjectiveRoot) (t : ZMod 11) (ht : t ≠ 0) (v : ZMod 11) :
    (∑ y : ZMod 11, (c22MatchedCyclotomic11IntegralGenerator q ^ t.val) ^ (v*y).val) =
      if v = 0 then (11 : C22MatchedCyclotomic11Integers) else 0 := by
  have hZero : t*v = 0 ↔ v = 0 := by
    rw [mul_eq_zero]
    simp only [ht, false_or]
  calc
    _ = ∑ y : ZMod 11, c22MatchedCyclotomic11IntegralGenerator q ^ ((t*v)*y).val := by
      refine Finset.sum_congr rfl ?_
      intro y _
      rw [c22_w1_integral_power_mul q t (v*y), mul_assoc t v y]
    _ = _ := by
      simp only [c22MatchedCyclotomic11_integralGenerator_geometric_sum q (t*v), hZero]

theorem c22_rankTwenty_w1_power_actual_geometric_sum
    (q : C22ProjectiveRoot) (t : ZMod 11) (ht : t ≠ 0) (v : ZMod 11) :
    (∑ y : ZMod 11, (c22ActualCRTPrimeRoot q ^ t.val) ^ (v*y).val) =
      if v = 0 then (11 : ℂ) else 0 := by
  let φ := c22RankTwentyW1IntegralEmbedding q
  let η := c22MatchedCyclotomic11IntegralGenerator q ^ t.val
  have h := congrArg φ (c22_rankTwenty_w1_power_integral_geometric_sum q t ht v)
  have hMapped : (∑ y : ZMod 11, (φ η) ^ (v*y).val) = if v = 0 then (11 : ℂ) else 0 := by
    by_cases hv : v = 0
    · simpa only [η, hv, ite_true, map_sum, map_pow, map_ofNat] using h
    · simpa only [η, ite_eq_right hv, map_sum, map_pow, map_zero] using h
  have hImage : φ η = c22ActualCRTPrimeRoot q ^ t.val :=
    c22_rankTwenty_w1_integralEmbedding_power q t
  rwa [hImage] at hMapped

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
