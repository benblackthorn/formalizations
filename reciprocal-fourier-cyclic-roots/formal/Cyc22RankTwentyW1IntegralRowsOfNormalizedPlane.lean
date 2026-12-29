module

public import Cyc22RankTwentyW1NormalizedRowDifference
public import Cyc22ActualMatchedCyclotomic11Residue
public import Mathlib.Algebra.Module.Pi
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.StdBasis

public section

/-! The width-three original B-plane yields integral constant row differences once its literal
normalized one-hole spectral lifts are supplied. The finite-dimensional argument is in
characteristic zero: the omitted output mode makes B a sum-zero plane, and its dimension makes
that whole plane available. The final identity is reflected faithfully into the integral ring,
never mapped from the field to characteristic two. Full actual affine spectral readback remains
an explicit input. No quartic, w0, or rank claim. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton (fourierEval)

attribute [local instance] c22CanonicalElevenNonzero
attribute [local instance] c22MatchedCyclotomic11Field

/-- The lift on literal B uses already modulated coefficients.
The normalized missing key is 0, and the only spectral correction
is at the normalized common key 1. No sign constraint is assigned
at that common key independently of the correction. -/
@[expose] def C22RankTwentyW1NormalizedLiteralBLifts {K : Type*} [Field K]
    (ξ : K) (T B C : Finset (ZMod 11)) (P : Submodule K (↥B → K)) : Prop :=
  ∀ c ∈ P, ∃ (a b : ZMod 11 → K) (τ : K),
    (∀ x ∈ C, a x = 0) ∧ (∀ x ∉ B, b x = 0) ∧
    (∀ x : ↥B, b x.val = c x) ∧ fourierEval ξ b 0 = 0 ∧
    (∀ y, fourierEval ξ a y =
      (if y ∈ T then (-1 : K) else 1) * fourierEval ξ b y + (if y = 1 then τ else 0))

private theorem c22_rankTwenty_w1_subtype_delta_sum {K : Type*} [Field K]
    (B : Finset (ZMod 11)) (j : ZMod 11) (hj : j ∈ B) :
    (∑ i : ↥B, if i.val = j then (1 : K) else 0) = 1 := by
  classical
  let i₀ : ↥B := ⟨j,hj⟩
  calc
    _ = if i₀.val = j then (1 : K) else 0 := by
      refine Finset.sum_eq_single_of_mem i₀ (Finset.mem_univ i₀) ?_
      intro i _ hi
      have hNe : i.val ≠ j := fun h => hi (Subtype.ext h)
      simp only [ite_eq_right hNe]
    _ = _ := ite_eq_left rfl

theorem c22_rankTwenty_w1_constant_rows_of_normalized_literal_B_plane
    {K : Type*} [Field K] {ξ : K} (hξ : IsPrimitiveRoot ξ 11)
    (T B C : Finset (ZMod 11)) (hB : B.card = 3)
    (P : Submodule K (↥B → K)) (hDim : 2 ≤ Module.finrank K ↥P)
    (hLift : C22RankTwentyW1NormalizedLiteralBLifts ξ T B C P) :
    ∀ x ∈ C, ∀ z ∈ C, ∀ j ∈ B, ∀ k ∈ B,
      c22RankTwentyW1IntegralRow ξ T x j - c22RankTwentyW1IntegralRow ξ T z j =
      c22RankTwentyW1IntegralRow ξ T x k - c22RankTwentyW1IntegralRow ξ T z k := by
  classical
  let : FiniteDimensional K (↥B → K) := Module.Finite.of_basis (Pi.basisFun K ↥B)
  let L := Fintype.linearCombination K (fun _ : ↥B => (1 : K))
  have hL (c : ↥B → K) : L c = ∑ i : ↥B, c i := by
    change (∑ i : ↥B, c i • (1 : K)) = _
    simp only [smul_eq_mul, mul_one]
  have hSubset : P ≤ L.ker := by
    intro c hc
    obtain ⟨a,b,τ,hC,hOff,hAt,hZero,hS⟩ := hLift c hc
    have hTotal : (∑ y : ZMod 11, b y) = 0 := by
      simpa only [fourierEval, ZMod.val_zero, zero_mul, pow_zero, mul_one] using hZero
    apply LinearMap.mem_ker.mpr
    rw [hL]
    calc
      _ = ∑ i : ↥B, b i.val := by
        refine Finset.sum_congr rfl ?_
        intro i _
        exact (hAt i).symm
      _ = ∑ y ∈ B, b y := Finset.sum_coe_sort B b
      _ = ∑ y : ZMod 11, b y := Finset.sum_subset (Finset.subset_univ B) (fun y _ hy => hOff y hy)
      _ = _ := hTotal
  obtain ⟨j₀,hj₀⟩ := Finset.card_pos.mp (show 0 < B.card by rw [hB]; decide)
  have hSurj : Function.Surjective L := by
    intro v
    refine ⟨fun i => v * (if i.val = j₀ then 1 else 0), ?_⟩
    rw [hL, ← Finset.mul_sum, c22_rankTwenty_w1_subtype_delta_sum B j₀ hj₀, mul_one]
  have hRange : L.range = ⊤ := LinearMap.range_eq_top.mpr hSurj
  have hDom : Module.finrank K (↥B → K) = 3 :=
    (Module.finrank_pi K).trans ((Fintype.card_coe B).trans hB)
  have hKerDim : Module.finrank K ↥L.ker = 2 := by
    have h := LinearMap.finrank_range_add_finrank_ker L
    rw [hRange, finrank_top, CommSemiring.finrank_self, hDom] at h
    omega
  have hPlane : P = L.ker :=
    Submodule.eq_of_le_of_finrank_le hSubset (by rw [hKerDim]; exact hDim)
  intro x hx z hz j hj k hk
  let c : ↥B → K := fun i => (if i.val = j then 1 else 0) - (if i.val = k then 1 else 0)
  have hc : c ∈ P := by
    rw [hPlane]
    apply LinearMap.mem_ker.mpr
    rw [hL]
    simp only [c, Finset.sum_sub_distrib, c22_rankTwenty_w1_subtype_delta_sum B j hj,
      c22_rankTwenty_w1_subtype_delta_sum B k hk, sub_self]
  obtain ⟨a,b,τ,hOffA,hOffB,hAt,_,hSpec⟩ := hLift c hc
  have hb (y : ZMod 11) : b y = (if y = j then 1 else 0) - (if y = k then 1 else 0) := by
    by_cases hy : y ∈ B
    · exact hAt ⟨y,hy⟩
    · have hyj : y ≠ j := fun h => hy (h.symm ▸ hj)
      have hyk : y ≠ k := fun h => hy (h.symm ▸ hk)
      rw [hOffB y hy, ite_eq_right hyj, ite_eq_right hyk, sub_self]
  have hX :=
      c22_rankTwenty_w1_normalized_row_at_omitted_input hξ T a b τ j k x hb hSpec (hOffA x hx)
  have hZ :=
      c22_rankTwenty_w1_normalized_row_at_omitted_input hξ T a b τ j k z hb hSpec (hOffA z hz)
  linear_combination hX - hZ

private theorem c22_rankTwenty_w1_integral_row_map
    {R K : Type*} [CommRing R] [Field K] (φ : R →+* K)
    (η : R) (T : Finset (ZMod 11)) (x j : ZMod 11) :
    φ (c22RankTwentyW1IntegralRow η T x j) = c22RankTwentyW1IntegralRow (φ η) T x j := by
  have hSign (y : ZMod 11) : φ (if y ∈ T then (-1 : R) else 1) =
      if y ∈ T then (-1 : K) else 1 := by
    by_cases h : y ∈ T
    · simp only [ite_eq_left h, map_neg, map_one]
    · simp only [ite_eq_right h, map_one]
  simp only [c22RankTwentyW1IntegralRow, c22RankTwentyW1IntegralSignedSum,
    map_mul, map_pow, map_sum, hSign]

/-- Any faithful map, in particular the named matched O₁₁→ℂ map,
reflects the constant row differences back into the integral source. -/
theorem c22_rankTwenty_w1_integral_rows_of_faithful_normalized_literal_B_plane
    {R K : Type*} [CommRing R] [Field K] (φ : R →+* K) (hφ : Function.Injective φ)
    (η : R) (hξ : IsPrimitiveRoot (φ η) 11) (T B C : Finset (ZMod 11)) (hB : B.card = 3)
    (P : Submodule K (↥B → K)) (hDim : 2 ≤ Module.finrank K ↥P)
    (hLift : C22RankTwentyW1NormalizedLiteralBLifts (φ η) T B C P) :
    ∀ x ∈ C, ∀ z ∈ C, ∀ j ∈ B, ∀ k ∈ B,
      c22RankTwentyW1IntegralRow η T x j - c22RankTwentyW1IntegralRow η T z j =
      c22RankTwentyW1IntegralRow η T x k - c22RankTwentyW1IntegralRow η T z k := by
  intro x hx z hz j hj k hk
  apply hφ
  simpa only [map_sub, c22_rankTwenty_w1_integral_row_map] using
    c22_rankTwenty_w1_constant_rows_of_normalized_literal_B_plane
      hξ T B C hB P hDim hLift x hx z hz j hj k hk

/-- A normalized affine scale t changes the root to the t-th power
of the same q-selected prime generator, while the physical C,B keys
are untouched. Normalized spectral lifts at this exact root remain
the only chart input to this specialization. -/
theorem c22Actual_rankTwenty_w1_matched_integral_rows_of_normalized_literal_B_plane
    (q : C22ProjectiveRoot) (t : ZMod 11) (ht : t ≠ 0)
    (T B C : Finset (ZMod 11)) (hB : B.card = 3) (P : Submodule ℂ (↥B → ℂ))
    (hDim : 2 ≤ Module.finrank ℂ ↥P)
    (hLift : C22RankTwentyW1NormalizedLiteralBLifts (c22ActualCRTPrimeRoot q ^ t.val) T B C P) :
    ∀ x ∈ C, ∀ z ∈ C, ∀ j ∈ B, ∀ k ∈ B,
      c22RankTwentyW1IntegralRow (c22MatchedCyclotomic11IntegralGenerator q ^ t.val) T x j -
        c22RankTwentyW1IntegralRow (c22MatchedCyclotomic11IntegralGenerator q ^ t.val) T z j =
      c22RankTwentyW1IntegralRow (c22MatchedCyclotomic11IntegralGenerator q ^ t.val) T x k -
        c22RankTwentyW1IntegralRow (c22MatchedCyclotomic11IntegralGenerator q ^ t.val) T z k := by
  let f := algebraMap C22MatchedCyclotomic11Integers C22MatchedCyclotomic11
  let φ := (c22MatchedCyclotomic11Embedding q).toRingHom.comp f
  have hf : Function.Injective f :=
    NumberField.RingOfIntegers.coe_injective (K := C22MatchedCyclotomic11)
  have hφ : Function.Injective φ := (c22MatchedCyclotomic11Embedding_injective q).comp hf
  let η := c22MatchedCyclotomic11IntegralGenerator q
  have hη : f η = c22MatchedCyclotomic11Generator :=
    (c22MatchedCyclotomic11Generator_isPrimitiveRoot q).coe_toInteger
  have hImage : φ (η ^ t.val) = c22ActualCRTPrimeRoot q ^ t.val := by
    change (c22MatchedCyclotomic11Embedding q) (f (η ^ t.val)) = _
    rw [map_pow, hη, map_pow, c22MatchedCyclotomic11Embedding_generator]
  have htVal : t.val ≠ 0 := fun h => ht ((ZMod.val_eq_zero t).mp h)
  have hNo : ¬ (11 : ℕ) ∣ t.val := fun h =>
    (not_le_of_gt (ZMod.val_lt t)) (Nat.le_of_dvd (Nat.pos_of_ne_zero htVal) h)
  have hPrim : IsPrimitiveRoot (φ (η ^ t.val)) 11 := by
    rw [hImage]
    exact (c22ActualCRTPrimeRoot_isPrimitiveRoot q).pow_of_coprime t.val
      ((Nat.prime_eleven.coprime_iff_not_dvd.mpr hNo).symm)
  exact c22_rankTwenty_w1_integral_rows_of_faithful_normalized_literal_B_plane φ hφ
    (η ^ t.val) hPrim T B C hB P hDim (hImage.symm ▸ hLift)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
