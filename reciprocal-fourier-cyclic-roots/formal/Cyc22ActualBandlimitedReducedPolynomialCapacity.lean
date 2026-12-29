module

public import Cyc22ActualLocalDividedColumnSaturation
public import Cyc22ActualJointNormalizedReducedDichotomy
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Degree.Operations

public section

/-! The actual positive prime Fourier support supplies exactly the frequency labels of an
integral word. Negate each exponent for the inverse transform, without changing its original
support label or the cardinality. The unit binomial moment matrix and the ordered selectors then
put the field-valued word in the displayed divided-column span. Local saturation gives its
reduced polynomial of degree at most k-1, including the empty-support zero word. This discharges
only the ReducedPolynomialCapacity input of the normalized support analysis. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton (fourierEval)

attribute [local instance] c22MatchedCyclotomic11Field
attribute [local instance] c22MatchedCyclotomic11CharZero
attribute [local instance] c22MatchedCyclotomic11ResidueIdeal_isPrime

private theorem c22_local_toField_denominator (q : C22ProjectiveRoot)
    (d : (c22MatchedCyclotomic11ResidueIdeal q).primeCompl) :
    IsUnit (algebraMap C22MatchedCyclotomic11Integers C22MatchedCyclotomic11 d) := by
  apply isUnit_iff_ne_zero.mpr
  intro hZero
  have hd : (d : C22MatchedCyclotomic11Integers) = 0 :=
    (NumberField.RingOfIntegers.coe_eq_zero_iff (K := C22MatchedCyclotomic11)).mp hZero
  exact (Ideal.mem_primeCompl_iff.mp d.property)
      (hd.symm ▸ (c22MatchedCyclotomic11ResidueIdeal q).zero_mem)

/-- Map from the localized cyclotomic integers to their ambient field. -/
def c22MatchedCyclotomic11LocalToField (q : C22ProjectiveRoot) :
    C22MatchedCyclotomic11AtResiduePrime q →+* C22MatchedCyclotomic11 :=
  IsLocalization.lift (M := (c22MatchedCyclotomic11ResidueIdeal q).primeCompl)
    (S := C22MatchedCyclotomic11AtResiduePrime q)
    (g := algebraMap C22MatchedCyclotomic11Integers C22MatchedCyclotomic11)
    (c22_local_toField_denominator q)

@[simp] theorem c22MatchedCyclotomic11LocalToField_algebraMap (q : C22ProjectiveRoot)
    (a : C22MatchedCyclotomic11Integers) :
    c22MatchedCyclotomic11LocalToField q (c22MatchedCyclotomic11ToLocalRing q a) =
      algebraMap C22MatchedCyclotomic11Integers C22MatchedCyclotomic11 a :=
  IsLocalization.lift_eq _ a

theorem c22MatchedCyclotomic11LocalToField_injective (q : C22ProjectiveRoot) :
    Function.Injective (c22MatchedCyclotomic11LocalToField q) := by
  refine (IsLocalization.injective_iff_map_algebraMap_eq
    (c22MatchedCyclotomic11ResidueIdeal q).primeCompl (c22MatchedCyclotomic11LocalToField q)).2 ?_
  intro a b
  constructor
  · intro h
    exact congrArg (c22MatchedCyclotomic11LocalToField q) h
  · intro h
    have hBase : algebraMap C22MatchedCyclotomic11Integers C22MatchedCyclotomic11 a =
        algebraMap C22MatchedCyclotomic11Integers C22MatchedCyclotomic11 b := by
      simpa only [c22MatchedCyclotomic11LocalToField_algebraMap] using h
    exact congrArg (c22MatchedCyclotomic11ToLocalRing q)
      ((NumberField.RingOfIntegers.coe_injective (K := C22MatchedCyclotomic11)) hBase)

@[simp] theorem c22MatchedCyclotomic11LocalToField_generator (q : C22ProjectiveRoot) :
    c22MatchedCyclotomic11LocalToField q (c22LocalBinomialGenerator q) =
      c22MatchedCyclotomic11Generator := by
  exact (c22MatchedCyclotomic11LocalToField_algebraMap q
    (c22MatchedCyclotomic11IntegralGenerator q)).trans
      (c22MatchedCyclotomic11Generator_isPrimitiveRoot q).coe_toInteger

private theorem c22_pow_mod_eleven (q : C22ProjectiveRoot) (n : ℕ) :
    c22MatchedCyclotomic11Generator ^ (n % 11) = c22MatchedCyclotomic11Generator ^ n := by
  simpa only [← (c22MatchedCyclotomic11Generator_isPrimitiveRoot q).eq_orderOf] using
    pow_mod_orderOf c22MatchedCyclotomic11Generator n

private theorem c22_inverse_character_pair (q : C22ProjectiveRoot) (r y x : ZMod 11) :
    c22MatchedCyclotomic11Generator ^ (r.val * y.val) *
      c22MatchedCyclotomic11Generator ^ ((-r).val * x.val) =
    (c22MatchedCyclotomic11Generator ^ (y - x).val) ^ r.val := by
  let m := r.val * y.val + (-r).val * x.val
  let n := (y - x).val * r.val
  have hCast : (m : ZMod 11) = (n : ZMod 11) := by
    simp only [m, n, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
    ring
  have hMod : m % 11 = n % 11 := (ZMod.natCast_eq_natCast_iff' m n 11).mp hCast
  rw [← pow_add, ← pow_mul]
  change c22MatchedCyclotomic11Generator ^ m = c22MatchedCyclotomic11Generator ^ n
  rw [← c22_pow_mod_eleven q m, ← c22_pow_mod_eleven q n, hMod]

private theorem c22_inverse_character_sum (q : C22ProjectiveRoot) (z : ZMod 11) :
    (∑ r : ZMod 11, (c22MatchedCyclotomic11Generator ^ z.val) ^ r.val) =
      if z = 0 then (11 : C22MatchedCyclotomic11) else 0 := by
  by_cases hz : z = 0
  · subst z
    simp only [ite_true, ZMod.val_zero, pow_zero, one_pow, Finset.sum_const,
      Finset.card_univ, ZMod.card, nsmul_one]; norm_num
  · let A := c22MatchedCyclotomic11Generator ^ z.val
    have hξ := c22MatchedCyclotomic11Generator_isPrimitiveRoot q
    have hA : A ≠ 1 :=
      hξ.pow_ne_one_of_pos_of_lt (fun h => hz ((ZMod.val_eq_zero z).mp h)) (ZMod.val_lt z)
    have hPow : A ^ (11 : ℕ) = 1 := by
      dsimp [A]
      rw [← pow_mul, Nat.mul_comm z.val 11, pow_mul, hξ.pow_eq_one, one_pow]
    have hGeom : (∑ r ∈ Finset.range 11, A ^ r) = 0 := by
      have hProd := mul_geom_sum A 11
      rw [hPow, sub_self] at hProd
      exact (mul_eq_zero.mp hProd).resolve_left (sub_ne_zero.mpr hA)
    rw [ite_eq_right hz]
    change (∑ r : Fin 11, A ^ r.val) = 0
    simpa only [Finset.sum_range] using hGeom

private theorem c22_matched_fourier_inverse_sum (q : C22ProjectiveRoot)
    (w : ZMod 11 → C22MatchedCyclotomic11) (x : ZMod 11) :
    (∑ r : ZMod 11, c22MatchedCyclotomic11Generator ^ ((-r).val * x.val) *
      fourierEval c22MatchedCyclotomic11Generator w r) = 11 * w x := by
  unfold fourierEval
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ y : ZMod 11, w y * (∑ r : ZMod 11,
        (c22MatchedCyclotomic11Generator ^ (y - x).val) ^ r.val) := by
      refine Finset.sum_congr rfl ?_
      intro y _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro r _
      rw [← c22_inverse_character_pair q r y x]
      ring
    _ = ∑ y : ZMod 11, w y * (if y = x then 11 else 0) := by
      simp only [c22_inverse_character_sum q, sub_eq_zero]
    _ = _ := by
      rw [Finset.sum_eq_single x]
      · simp [mul_comm]
      · intro y _ hy
        simp [hy]
      · simp

private theorem c22_matched_fourier_inverse (q : C22ProjectiveRoot)
    (w : ZMod 11 → C22MatchedCyclotomic11) (x : ZMod 11) :
    w x = ∑ r : ZMod 11, c22MatchedCyclotomic11Generator ^ ((-r).val * x.val) *
        ((11 : C22MatchedCyclotomic11)⁻¹ * fourierEval c22MatchedCyclotomic11Generator w r) := by
  have h11 : (11 : C22MatchedCyclotomic11) ≠ 0 := by norm_num
  symm
  calc
    _ = (11 : C22MatchedCyclotomic11)⁻¹ * (∑ r : ZMod 11,
        c22MatchedCyclotomic11Generator ^ ((-r).val * x.val) *
          fourierEval c22MatchedCyclotomic11Generator w r) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro r _
      ring
    _ = _ := by
      rw [c22_matched_fourier_inverse_sum q, ← mul_assoc, inv_mul_cancel₀ h11, one_mul]

/-- Inclusion of an already indexed positive-character word into the
ordered divided-column span. In this direction the new coefficient
is the field moment times the corresponding power of π, not a division. -/
theorem c22MatchedCyclotomic11_dividedColumnSpan_of_characterExpansion (q : C22ProjectiveRoot)
    {k : ℕ} (v : Fin k → ZMod 11) (hv : Function.Injective v)
    (w : ZMod 11 → C22MatchedCyclotomic11Integers) (c : Fin k → C22MatchedCyclotomic11)
    (hChar : ∀ x, algebraMap C22MatchedCyclotomic11Integers C22MatchedCyclotomic11 (w x) =
      ∑ i : Fin k, c22MatchedCyclotomic11Generator ^ ((v i).val * x.val) * c i) :
    ∃ a : Fin k → C22MatchedCyclotomic11, ∀ x,
      c22MatchedCyclotomic11LocalToField q (c22MatchedCyclotomic11ToLocalRing q (w x)) =
        ∑ d : Fin k, c22MatchedCyclotomic11LocalToField q
          ((c22LocalDividedBinomialColumn q v hv d).value x) * a d := by
  let f := c22MatchedCyclotomic11LocalToField q
  let B := fun d => c22LocalDividedBinomialColumn q v hv d
  let M := c22LocalBinomialMomentMatrix q v
  let C : Matrix (Fin k) (Fin k) (C22MatchedCyclotomic11AtResiduePrime q) :=
    Matrix.of fun i d => (B d).weights i
  have hMC : M * C = 1 := by
    apply Matrix.ext
    intro j d
    simpa only [Matrix.mul_apply, Matrix.one_apply, M, C, Matrix.of_apply,
      c22LocalBinomialMomentMatrix_apply, c22LocalBinomialMoment, mul_comm] using (B d).moments j
  have hM : IsUnit M := M.isUnit_iff_isUnit_det.2 (c22LocalBinomialMomentMatrix_det_isUnit q v hv)
  have hMK : IsUnit (f.mapMatrix M) := hM.map (f.mapMatrix (m := Fin k))
  have hMCK : f.mapMatrix M * f.mapMatrix C = 1 := by
    rw [← (f.mapMatrix (m := Fin k)).map_mul M C, hMC, map_one]
  let μ := (f.mapMatrix M).mulVec c
  have hC : (f.mapMatrix C).mulVec μ = c := by
    apply (Matrix.mulVec_injective_iff_isUnit.2 hMK)
    change (f.mapMatrix M).mulVec ((f.mapMatrix C).mulVec μ) = μ
    rw [Matrix.mulVec_mulVec, hMCK, Matrix.one_mulVec]
  have hc (i : Fin k) : c i = ∑ d : Fin k, f ((B d).weights i) * μ d :=
    (congrFun hC i).symm
  refine ⟨fun d => f (c22LocalBinomialRootSubOne q) ^ d.val * μ d, fun x => ?_⟩
  calc
    _ = ∑ i : Fin k, c22MatchedCyclotomic11Generator ^ ((v i).val * x.val) * c i := by
      rw [c22MatchedCyclotomic11LocalToField_algebraMap]
      exact hChar x
    _ = ∑ d : Fin k,
        (∑ i : Fin k, f ((B d).weights i) * c22MatchedCyclotomic11Generator ^ ((v i).val * x.val)) *
          μ d := by
      simp only [hc, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro d _
      refine Finset.sum_congr rfl ?_
      intro i _
      ring
    _ = _ := by
      refine Finset.sum_congr rfl ?_
      intro d _
      have h := congrArg f ((B d).word_eq_and_residue x).1
      simp only [f, map_sum, map_mul, map_pow, c22MatchedCyclotomic11LocalToField_generator] at h
      change (∑ i : Fin k, f ((B d).weights i) *
          c22MatchedCyclotomic11Generator ^ ((v i).val * x.val)) * μ d =
        f ((B d).value x) * (f (c22LocalBinomialRootSubOne q) ^ d.val * μ d)
      rw [h]
      ring

/-- Exact reduced degree controlled by the support of the actual
positive transform of the field-valued image of the integral word. -/
theorem c22MatchedCyclotomic11_bandlimited_reducedPolynomial (q : C22ProjectiveRoot)
    (w : ZMod 11 → C22MatchedCyclotomic11Integers) :
    C22InReducedPolynomialSpace
      ((C22MatchedJointNormalizedCRT.coefficientSupport
        (fourierEval c22MatchedCyclotomic11Generator
          (fun r => algebraMap C22MatchedCyclotomic11Integers
              C22MatchedCyclotomic11 (w r)))).card - 1)
      (fun r => c22MatchedCyclotomic11ResidueMap q (w r)) := by
  classical
  let wK := fun r => algebraMap C22MatchedCyclotomic11Integers C22MatchedCyclotomic11 (w r)
  let F := fourierEval c22MatchedCyclotomic11Generator wK
  let S := C22MatchedJointNormalizedCRT.coefficientSupport F
  let k := S.card
  let e : Fin k ≃ ↥S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let r := fun i : Fin k => (e i).val
  let v := fun i : Fin k => -(r i)
  have hr : Function.Injective r := fun _ _ h => e.injective (Subtype.ext h)
  have hv : Function.Injective v := by
    intro i j h
    apply hr
    change -(r i) = -(r j) at h
    simpa only [neg_neg] using congrArg (fun a : ZMod 11 => -a) h
  let c := fun i : Fin k => (11 : C22MatchedCyclotomic11)⁻¹ * F (r i)
  have hChar (x : ZMod 11) : wK x =
      ∑ i : Fin k, c22MatchedCyclotomic11Generator ^ ((v i).val * x.val) * c i := by
    let g := fun a : ZMod 11 => c22MatchedCyclotomic11Generator ^ ((-a).val * x.val) *
      ((11 : C22MatchedCyclotomic11)⁻¹ * F a)
    have hErase : (∑ a ∈ S, g a) = ∑ a : ZMod 11, g a := by
      apply Finset.sum_subset (Finset.subset_univ S)
      intro a _ ha
      have hZero : F a = 0 := by
        by_contra hh
        exact ha ((C22MatchedJointNormalizedCRT.mem_coefficientSupport F a).mpr hh)
      simp only [g, hZero, mul_zero]
    have hIndex : (∑ i : Fin k, g (r i)) = ∑ a ∈ S, g a := by
      calc
        _ = ∑ a : ↥S, g a := Fintype.sum_equiv e _ _ (fun _ => rfl)
        _ = _ := Finset.sum_coe_sort S g
    calc
      _ = ∑ a : ZMod 11, g a := c22_matched_fourier_inverse q wK x
      _ = ∑ a ∈ S, g a := hErase.symm
      _ = ∑ i : Fin k, g (r i) := hIndex.symm
      _ = _ := rfl
  obtain ⟨a, ha⟩ :=
    c22MatchedCyclotomic11_dividedColumnSpan_of_characterExpansion q v hv w c hChar
  let wL := fun x => c22MatchedCyclotomic11ToLocalRing q (w x)
  obtain ⟨b, _, _, hb⟩ := c22Local_dividedColumnSpan_saturated q v hv r hr
    (c22MatchedCyclotomic11LocalToField q) (c22MatchedCyclotomic11LocalToField_injective q) wL a ha
  let ρ := c22MatchedCyclotomic11LocalResidueMap q
  let P : Polynomial (ZMod 11) := ∑ d : Fin k, Polynomial.C (ρ (b d)) * Polynomial.X ^ d.val
  refine ⟨P, ?_, fun x => ?_⟩
  · change P.natDegree ≤ k - 1
    unfold P
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ ?_
    intro d _
    have hd := d.isLt
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      ((Polynomial.natDegree_X_pow_le d.val).trans (by omega))
  · calc
      _ = ∑ d : Fin k, ρ (b d) * x ^ d.val := by
        simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
      _ = ρ (wL x) := by simpa only [mul_comm] using (hb x).symm
      _ = _ := c22MatchedCyclotomic11LocalResidueMap_algebraMap q (w x)

/-- The two-channel polynomial bound uses a joint normalization and both original support
counts. -/
theorem C22MatchedJointNormalizedCRT.reducedPolynomialCapacity
    {q : C22ProjectiveRoot} {a b : ZMod 11 → C22MatchedCyclotomic11}
    (W : C22MatchedJointNormalizedCRT q a b) : W.ReducedPolynomialCapacity :=
  ⟨c22MatchedCyclotomic11_bandlimited_reducedPolynomial q W.plusInt,
    c22MatchedCyclotomic11_bandlimited_reducedPolynomial q W.minusInt⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
