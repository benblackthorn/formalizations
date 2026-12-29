module

public import Cyc22ActualBandlimitedReducedPolynomialCapacity
public import Mathlib.Algebra.BigOperators.Fin

public section

/-! The same positive order-eleven root works for both orientations. Two positive transforms
give eleven times reflection of the original argument, not the identity without reflection. For
the two parity channels the reverse outputs are 22 times the corresponding reflected original
channels. The reflected literal supports have the original cardinalities. Only after this field
calculation is a second, separate integral normalization chosen. Each orientation uses its own
exact capacity and its own support dichotomy, not the other's reductions. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton (fourierEval)

attribute [local instance] c22MatchedCyclotomic11Field
attribute [local instance] c22MatchedCyclotomic11CharZero

private theorem c22_reverse_phase_pair {K : Type*} [Field K] (ξ : K)
    (hξ : IsPrimitiveRoot ξ 11) (r x y : ZMod 11) :
    ξ ^ (x.val * r.val) * ξ ^ (r.val * y.val) = (ξ ^ (x + y).val) ^ r.val := by
  let m := x.val * r.val + r.val * y.val
  let n := (x + y).val * r.val
  have hCast : (m : ZMod 11) = (n : ZMod 11) := by
    simp only [m, n, Nat.cast_mul, Nat.cast_add, ZMod.natCast_zmod_val]
    ring
  have hMod : m % 11 = n % 11 := (ZMod.natCast_eq_natCast_iff' m n 11).mp hCast
  have hPow (j : ℕ) : ξ ^ (j % 11) = ξ ^ j := by
    simpa only [← hξ.eq_orderOf] using pow_mod_orderOf ξ j
  rw [← pow_add, ← pow_mul]
  change ξ ^ m = ξ ^ n
  exact (hPow m).symm.trans ((congrArg (fun z : ℕ => ξ ^ z) hMod).trans (hPow n))

private theorem c22_reverse_phase_sum {K : Type*} [Field K] (ξ : K)
    (hξ : IsPrimitiveRoot ξ 11) (z : ZMod 11) :
    (∑ r : ZMod 11, (ξ ^ z.val) ^ r.val) = if z = 0 then (11 : K) else 0 := by
  by_cases hz : z = 0
  · subst z
    simp only [ite_true, ZMod.val_zero, pow_zero, one_pow, Finset.sum_const,
      Finset.card_univ, ZMod.card, nsmul_one]; norm_num
  · let A := ξ ^ z.val
    have hOne : A ≠ 1 :=
      hξ.pow_ne_one_of_pos_of_lt (fun h => hz ((ZMod.val_eq_zero z).mp h)) (ZMod.val_lt z)
    have hPow : A ^ (11 : ℕ) = 1 := by
      dsimp [A]
      rw [← pow_mul, Nat.mul_comm z.val 11, pow_mul, hξ.pow_eq_one, one_pow]
    have hSum : (∑ r ∈ Finset.range 11, A ^ r) = 0 := by
      have h := mul_geom_sum A 11
      rw [hPow, sub_self] at h
      exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hOne)
    rw [ite_eq_right hz]
    change (∑ r : Fin 11, A ^ r.val) = 0
    simpa only [Finset.sum_range] using hSum

/-- Positive Fourier squared on one exact supplied root. The involution
is on the index, so no second field or cyclotomic generator is chosen. -/
theorem c22_fourierEval_positive_twice {K : Type*} [Field K] (ξ : K)
    (hξ : IsPrimitiveRoot ξ 11) (w : ZMod 11 → K) (x : ZMod 11) :
    fourierEval ξ (fourierEval ξ w) x = 11 * w (-x) := by
  simp only [fourierEval, Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ y : ZMod 11, w y * (∑ r : ZMod 11, (ξ ^ (x + y).val) ^ r.val) := by
      refine Finset.sum_congr rfl ?_
      intro y _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro r _
      rw [← c22_reverse_phase_pair ξ hξ r x y]
      ring
    _ = ∑ y : ZMod 11, w y * (if y = -x then 11 else 0) := by
      refine Finset.sum_congr rfl ?_
      intro y _
      rw [c22_reverse_phase_sum ξ hξ]
      by_cases hy : y = -x
      · simp [hy]
      · have hNot : x + y ≠ 0 := by
          intro h
          apply hy
          calc
            y = (x + y) - x := by ring
            _ = -x := by rw [h, zero_sub]
        simp only [ite_eq_right hy, ite_eq_right hNot]
    _ = _ := by
      rw [Finset.sum_eq_single (-x)]
      · simp [mul_comm]
      · intro y _ hy
        simp [hy]
      · simp

theorem c22_fourierEval_add {K : Type*} [Field K] (ξ : K)
    (u v : ZMod 11 → K) (x : ZMod 11) :
    fourierEval ξ (fun y => u y + v y) x = fourierEval ξ u x + fourierEval ξ v x := by
  simp only [fourierEval, add_mul, Finset.sum_add_distrib]

theorem c22_fourierEval_sub {K : Type*} [Field K] (ξ : K)
    (u v : ZMod 11 → K) (x : ZMod 11) :
    fourierEval ξ (fun y => u y - v y) x = fourierEval ξ u x - fourierEval ξ v x := by
  simp only [fourierEval, sub_mul, Finset.sum_sub_distrib]

theorem c22_fourierEval_scale {K : Type*} [Field K] (ξ c : K)
    (u : ZMod 11 → K) (x : ZMod 11) :
    fourierEval ξ (fun y => c * u y) x = c * fourierEval ξ u x := by
  simp only [fourierEval, mul_assoc, Finset.mul_sum]

/-- Residue mask reflected by additive inversion. -/
@[expose] def c22ReflectResidueMask (S : Finset (ZMod 11)) : Finset (ZMod 11) :=
  S.map ⟨fun x => -x, fun _ _ h => by
    simpa only [neg_neg] using congrArg (fun x : ZMod 11 => -x) h⟩

theorem c22_mem_reflectResidueMask (S : Finset (ZMod 11)) (x : ZMod 11) :
    x ∈ c22ReflectResidueMask S ↔ -x ∈ S := by
  constructor
  · intro h
    obtain ⟨y, hy, hxy⟩ := Finset.mem_map.mp h
    have he : y = -x := by
      change -y = x at hxy
      simpa only [neg_neg] using congrArg (fun a : ZMod 11 => -a) hxy
    exact he ▸ hy
  · intro h
    exact Finset.mem_map.mpr ⟨-x, h, neg_neg x⟩

@[simp] theorem c22_card_reflectResidueMask (S : Finset (ZMod 11)) :
    (c22ReflectResidueMask S).card = S.card :=
  Finset.card_map _

namespace C22MatchedJointNormalizedCRT

variable {q : C22ProjectiveRoot} {a b : ZMod 11 → C22MatchedCyclotomic11}
  (W : C22MatchedJointNormalizedCRT q a b)

/-- Forward transform of the sum as an input to the reverse calculation. -/
abbrev reverseInputPlus : ZMod 11 → C22MatchedCyclotomic11 :=
  fourierEval c22MatchedCyclotomic11Generator W.plusK

/-- Forward transform of the difference as an input to the reverse calculation. -/
abbrev reverseInputMinus : ZMod 11 → C22MatchedCyclotomic11 :=
  fourierEval c22MatchedCyclotomic11Generator W.minusK

/-- The field readback precedes any reverse normalization. Both
transforms are at the same primitive ξ, and both reflected arguments
remain plain literal ZMod 11 labels. -/
theorem reverse_positive_output (x : ZMod 11) :
    fourierEval c22MatchedCyclotomic11Generator
      (fun r => W.reverseInputPlus r + W.reverseInputMinus r) x = 22 * W.leftK (-x) ∧
    fourierEval c22MatchedCyclotomic11Generator
      (fun r => W.reverseInputPlus r - W.reverseInputMinus r) x = 22 * W.rightK (-x) := by
  let ξ := c22MatchedCyclotomic11Generator
  have hPlus : W.plusK = fun y => W.leftK y + W.rightK y := by
    funext y
    exact map_add (algebraMap C22MatchedCyclotomic11Integers C22MatchedCyclotomic11)
        (W.left y) (W.right y)
  have hMinus : W.minusK = fun y => W.leftK y - W.rightK y := by
    funext y
    exact map_sub (algebraMap C22MatchedCyclotomic11Integers C22MatchedCyclotomic11)
        (W.left y) (W.right y)
  have hLeft : (fun r => W.reverseInputPlus r + W.reverseInputMinus r) =
      fun r => 2 * fourierEval ξ W.leftK r := by
    funext r
    change fourierEval ξ W.plusK r + fourierEval ξ W.minusK r = 2 * fourierEval ξ W.leftK r
    rw [hPlus, hMinus, c22_fourierEval_add, c22_fourierEval_sub]
    ring
  have hRight : (fun r => W.reverseInputPlus r - W.reverseInputMinus r) =
      fun r => 2 * fourierEval ξ W.rightK r := by
    funext r
    change fourierEval ξ W.plusK r - fourierEval ξ W.minusK r = 2 * fourierEval ξ W.rightK r
    rw [hPlus, hMinus, c22_fourierEval_add, c22_fourierEval_sub]
    ring
  constructor
  · rw [hLeft, c22_fourierEval_scale]
    change 2 * fourierEval ξ (fourierEval ξ W.leftK) x = _
    rw [c22_fourierEval_positive_twice ξ (c22MatchedCyclotomic11Generator_isPrimitiveRoot q)]
    ring
  · rw [hRight, c22_fourierEval_scale]
    change 2 * fourierEval ξ (fourierEval ξ W.rightK) x = _
    rw [c22_fourierEval_positive_twice ξ (c22MatchedCyclotomic11Generator_isPrimitiveRoot q)]
    ring

/-- A new normalization on the reverse input pair, with exact masks
before any coefficient is reduced. No equality of the two selected
normalization scalars is assumed or needed. -/
theorem exists_reverseNormalized (hPlus : W.plusFrequencySupport.Nonempty) :
    ∃ V : C22MatchedJointNormalizedCRT q W.reverseInputPlus W.reverseInputMinus,
      V.leftSupport = W.plusFrequencySupport ∧ V.rightSupport = W.minusFrequencySupport ∧
      V.plusFrequencySupport = c22ReflectResidueMask W.leftSupport ∧
      V.minusFrequencySupport = c22ReflectResidueMask W.rightSupport := by
  obtain ⟨r, hr⟩ := hPlus
  have hLive : ∃ y, W.reverseInputPlus y ≠ 0 ∨ W.reverseInputMinus y ≠ 0 :=
    ⟨r, Or.inl ((mem_coefficientSupport _ _).mp hr)⟩
  obtain ⟨V⟩ := c22_exists_matchedJointNormalizedCRT q W.reverseInputPlus W.reverseInputMinus hLive
  obtain ⟨hl, hh, _, _, hFPlus, hFMinus⟩ := V.exact_field_zero_patterns
  have h22 : (22 : C22MatchedCyclotomic11) ≠ 0 := by norm_num
  refine ⟨V, ?_, ?_, ?_, ?_⟩
  · ext x
    simpa only [mem_coefficientSupport] using not_congr (hl x)
  · ext x
    simpa only [mem_coefficientSupport] using not_congr (hh x)
  · ext x
    have hz := hFPlus x
    simp only [(W.reverse_positive_output x).1, mul_eq_zero, h22, false_or] at hz
    simpa only [c22_mem_reflectResidueMask, mem_coefficientSupport] using not_congr hz
  · ext x
    have hz := hFMinus x
    simp only [(W.reverse_positive_output x).2, mul_eq_zero, h22, false_or] at hz
    simpa only [c22_mem_reflectResidueMask, mem_coefficientSupport] using not_congr hz

/-- Both conditional inequalities at the original sizes, with reversals
only of the two shore roles. If the total is below 24 their alternatives
are opposite. All four field supports, not the separate reductions,
are required to be nonempty. -/
theorem twoDirectionReducedSupportDichotomy
    (hA : W.leftSupport.Nonempty) (hB : W.rightSupport.Nonempty)
    (hU : W.plusFrequencySupport.Nonempty) (hV : W.minusFrequencySupport.Nonempty) :
    ∃ V : C22MatchedJointNormalizedCRT q W.reverseInputPlus W.reverseInputMinus,
      let s := W.leftSupport.card + W.rightSupport.card
      let r := min W.leftSupport.card W.rightSupport.card
      let t := W.plusFrequencySupport.card + W.minusFrequencySupport.card
      let e := min W.plusFrequencySupport.card W.minusFrequencySupport.card
      let F := C22ReducedChannelsCoincident W.plusReduced W.minusReduced
      let R := C22ReducedChannelsCoincident V.plusReduced V.minusReduced
      ((F ∧ r + 12 ≤ s + e) ∨ (¬ F ∧ e + 12 ≤ r + t)) ∧
      ((R ∧ e + 12 ≤ t + r) ∨ (¬ R ∧ r + 12 ≤ e + s)) ∧
      (s + t < 24 → (F ∧ ¬ R) ∨ (¬ F ∧ R)) := by
  obtain ⟨V, hLeft, hRight, hOutPlus, hOutMinus⟩ := W.exists_reverseNormalized hU
  have hRevPlus : V.plusFrequencySupport.Nonempty := by
    rw [hOutPlus]
    obtain ⟨x, hx⟩ := hA
    exact ⟨-x, (c22_mem_reflectResidueMask _ _).2 (by simpa only [neg_neg] using hx)⟩
  have hRevMinus : V.minusFrequencySupport.Nonempty := by
    rw [hOutMinus]
    obtain ⟨x, hx⟩ := hB
    exact ⟨-x, (c22_mem_reflectResidueMask _ _).2 (by simpa only [neg_neg] using hx)⟩
  have hFor := W.reducedSupportDichotomy_of_capacity hU hV W.reducedPolynomialCapacity
  have hRev := V.reducedSupportDichotomy_of_capacity hRevPlus hRevMinus V.reducedPolynomialCapacity
  unfold ReducedSupportDichotomy at hRev
  simp only [hLeft, hRight, hOutPlus, hOutMinus, c22_card_reflectResidueMask] at hRev
  refine ⟨V, hFor, hRev, fun hTotal => ?_⟩
  exact c22_support_dichotomy_branches_opposite _ _ _ _ _ _ hTotal hFor hRev

end C22MatchedJointNormalizedCRT
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
