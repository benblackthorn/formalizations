/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Results
public import HadamardCount.GramMatrix.HadamardMatrix
public import HadamardCount.PartialHadamard.Survival.SupportedNetsExist
public import HadamardCount.PartialHadamard.Survival.SurvivalMain
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Examples of the results

The examples include matrices of order two, the lattice `ℤ` in `ℝ`, and the uniform
Rademacher measure on `Bool`. They also include `n = 10^32` for Lemmas 4.2 and 4.3 and
the orders `4(i + 1)` for the entropy limit. The examples for Proposition 4.1 give the
existence statements at one order. For Remark 4.5, the count `davisExampleCount`
satisfies the hypotheses `DavisExpansion` and `DavisUniform`, so the change of
normalization applies to it; for `partialHadamardCount` the examples keep those
hypotheses.
-/

public section

noncomputable section

namespace HadamardCount.Examples

open Counting Counting.Cyclotomic
open Listing Listing.Instructions
open LatticePoints LatticePoints.Density Sharpness
open PartialHadamard
open Filter MeasureTheory Module Matrix
open scoped BigOperators Topology ContDiff InnerProductSpace

/-! ### Matrices and lattices used by several examples -/

/-- The order-two Hadamard Gram matrix `2 I₂`. -/
@[expose]
def gram2 : ZMat 2 2 := (2 : ℤ) • (1 : ZMat 2 2)

private theorem gram2_symm : gram2.IsSymm :=
  Matrix.isSymm_one.smul (2 : ℤ)

theorem gram2_rowCap : PerRowCap 2 gram2 1 := by
  intro i
  fin_cases i <;> simp [gram2]

theorem gram2_trace : Matrix.trace gram2 = 4 := by
  simp [gram2, Matrix.trace, Matrix.diag]

theorem hadamardMatrix2_gram : rowGram hadamardMatrix2 = gram2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rowGram, hadamardMatrix2, gram2, Matrix.mul_apply, Fin.sum_univ_two]

private theorem hadamardMatrix2_sign :
    ∀ i j : Fin 2, Alphabet.sign.Allows (hadamardMatrix2 i j) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [hadamardMatrix2, Alphabet.Allows]

private theorem intSpan_mem_iff (x : ℝ) :
    x ∈ Submodule.span ℤ ({(1 : ℝ)} : Set ℝ) ↔ ∃ m : ℤ, x = (m : ℝ) := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨m, rfl⟩; exact ⟨m, by simp⟩
  · rintro ⟨m, rfl⟩; exact ⟨m, by simp⟩

private theorem intSpan_weaklyStable :
    WeaklyStableGram 1 (Submodule.span ℤ ({(1 : ℝ)} : Set ℝ)) := by
  refine ⟨one_pos, fun k u hu hdet => ?_⟩
  rw [one_pow]
  have hmem : ∀ i : Fin k, ∃ m : ℤ, u i = (m : ℝ) :=
    fun i => (intSpan_mem_iff (u i)).mp (hu i)
  choose m hm using hmem
  let M : Matrix (Fin k) (Fin k) ℤ := fun i j => m i * m j
  have hcast : Matrix.gram ℝ u = (Int.castRingHom ℝ).mapMatrix M := by
    ext i j
    change ⟪u i, u j⟫_ℝ = ((m i * m j : ℤ) : ℝ)
    rw [hm i, hm j, RCLike.inner_apply, conj_trivial]
    push_cast
    ring
  have hdet_eq : (Matrix.gram ℝ u).det = ((M.det : ℤ) : ℝ) := by
    rw [hcast, ← RingHom.map_det (Int.castRingHom ℝ) M]
    rfl
  rw [hdet_eq] at hdet ⊢
  have hpos : (0 : ℤ) < M.det := by exact_mod_cast hdet
  have hone : (1 : ℤ) ≤ M.det := by omega
  exact_mod_cast hone

private theorem intSpan_dualWeaklyStable :
    DualWeaklyStable (Submodule.span ℤ ({(1 : ℝ)} : Set ℝ)) := by
  intro k u hpair hdet
  have hu : ∀ i : Fin k, u i ∈ Submodule.span ℤ ({(1 : ℝ)} : Set ℝ) := by
    intro i
    obtain ⟨m, hm⟩ := hpair i 1 (Submodule.subset_span rfl)
    rw [intSpan_mem_iff]
    refine ⟨m, ?_⟩
    simpa [RCLike.inner_apply, mul_one] using hm
  simpa only [one_pow] using intSpan_weaklyStable.2 k u hu hdet

/-- The standard one-element basis of `ℝ` over `ℝ`. -/
@[expose]
noncomputable def basisR1 : Basis (Fin 1) ℝ ℝ := Basis.singleton (Fin 1) ℝ

/-- The standard one-element basis of the top submodule of `ℝ`. -/
@[expose]
noncomputable def basisTopR1 : Basis (Fin 1) ℝ (⊤ : Submodule ℝ ℝ) :=
  basisR1.map (Submodule.topEquiv.symm)

private theorem range_basisR1 :
    Submodule.span ℤ (Set.range basisR1) = Submodule.span ℤ ({(1 : ℝ)} : Set ℝ) := by
  congr 1
  ext x
  simp [basisR1]

private theorem covolumeLowerBound_intSpan :
    CovolumeLowerBound (Submodule.span ℤ ({(1 : ℝ)} : Set ℝ)) 1 :=
  ((weaklyStableGram_iff_covolumeLowerBound _ _).mp intSpan_weaklyStable).2

private theorem scale_two_intSpan :
    scaleLattice (2 : ℝ)⁻¹ (Submodule.span ℤ ({(2 : ℝ)} : Set ℝ)) =
      Submodule.span ℤ ({(1 : ℝ)} : Set ℝ) := by
  ext x
  simp only [scaleLattice, Submodule.mem_map, Submodule.mem_span_singleton, zsmul_eq_mul]
  constructor
  · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
    refine ⟨m, ?_⟩
    change (m : ℝ) * 1 = (2 : ℝ)⁻¹ * ((m : ℝ) * 2)
    ring
  · rintro ⟨m, rfl⟩
    refine ⟨(m : ℝ) * 2, ⟨m, rfl⟩, ?_⟩
    change (2 : ℝ)⁻¹ * ((m : ℝ) * 2) = (m : ℝ) * 1
    ring

private theorem covolumeLowerBound_basisTopR1_sub :
    CovolumeLowerBound (Submodule.span ℤ (Set.range basisTopR1)) 1 := by
  refine ((weaklyStableGram_iff_covolumeLowerBound _ _).mp ⟨one_pos, fun m u hu hdet => ?_⟩).2
  rw [one_pow]
  have hrange : Set.range basisTopR1 = {basisTopR1 0} := by
    ext z
    simp [Fin.exists_fin_one, eq_comm]
  have hu' : ∀ i : Fin m, ((u i : (⊤ : Submodule ℝ ℝ)) :
    ℝ) ∈ Submodule.span ℤ ({(1 : ℝ)} : Set ℝ) := by
    intro i
    have hi := hu i
    rw [hrange, Submodule.mem_span_singleton] at hi
    obtain ⟨c, hc⟩ := hi
    rw [intSpan_mem_iff]
    refine ⟨c, ?_⟩
    have hval := congrArg (fun z : (⊤ : Submodule ℝ ℝ) => (z : ℝ)) hc
    simpa [basisTopR1, basisR1] using hval.symm
  have hgram : Matrix.gram ℝ u = Matrix.gram ℝ (fun i =>
    ((u i : (⊤ : Submodule ℝ ℝ)) : ℝ)) := by
    ext i j; rfl
  rw [hgram] at hdet ⊢
  simpa only [one_pow] using
    intSpan_weaklyStable.2 m (fun i => ((u i : (⊤ : Submodule ℝ ℝ)) : ℝ)) hu' hdet

theorem one_le_cStar_mul_1e32_div_log :
    ((1 : ℕ) : ℝ) ≤ cStar * ((10 ^ 32 : ℕ) : ℝ) / Real.log
      ((10 ^ 32 : ℕ) : ℝ) := by
  have hlog_pos : 0 < Real.log ((10 ^ 32 : ℕ) : ℝ) := by
    apply Real.log_pos; norm_num
  rw [le_div_iff₀ hlog_pos]
  have hlog_small : Real.log ((10 ^ 32 : ℕ) : ℝ) ≤ 100 := by
    have hpow : ((10 ^ 32 : ℕ) : ℝ) = (10 : ℝ) ^ (32 : ℕ) := by norm_num
    rw [hpow, Real.log_pow]
    have h10 : Real.log (10 : ℝ) ≤ 3 := by
      have he : (10 : ℝ) ≤ Real.exp 3 := by
        have h27 : (2.7 : ℝ) ≤ Real.exp 1 := le_trans (by norm_num) Real.exp_one_gt_d9.le
        have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h3]
        nlinarith [sq_nonneg (Real.exp 1 - 2.7)]
      exact (Real.log_le_iff_le_exp (by norm_num)).mpr he
    have h32 : ((32 : ℕ) : ℝ) = 32 := by norm_num
    rw [h32]
    linarith
  unfold cStar
  norm_num at hlog_small ⊢
  linarith

/-! ### 1. Theorem 3.1: `HadamardCount.Counting.multiscale_bound` -/

theorem example_multiscale_bound :
    (∃ C : ℝ, 0 < C ∧
      logCount (HadamardCount.hadamardCount 2) ≤ C * (2 : ℝ) ^ 2 / Real.log (3 * (2 : ℝ))) ∧
    (∃ C : ℝ, 0 < C ∧
      logCount (realizationCount 2 2 gram2) ≤ C * (2 : ℝ) ^ 2 / Real.log (3 * (2 : ℝ))) := by
  obtain ⟨⟨C1, hC1, hH⟩, hZ⟩ := Counting.multiscale_bound
  obtain ⟨C2, hC2, hG⟩ := hZ 1 le_rfl
  exact ⟨⟨C1, hC1, hH 2 le_rfl⟩,
    ⟨C2, hC2, hG 2 2 (by decide) (by decide) le_rfl gram2 gram2_symm gram2_rowCap⟩⟩

/-! ### 2. Theorem 3.3: `HadamardCount.Counting.single_scale_bound` -/

theorem example_single_scale_bound :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      logCount (realizationCount 2 2 gram2) ≤
        C₁ * (2 : ℝ) ^ 2 * (Real.log (Real.log (3 + (2 : ℝ)))) ^ 2 / Real.log
          (3 + (2 : ℝ)) ∧
      logCount (signRealizations 2 2 gram2).ncard ≤
        C₁ * (2 : ℝ) ^ 2 * Real.log (Real.log (3 + (2 : ℝ))) / Real.log (3 + (2 : ℝ)) ∧
      logCount (realizationCount 2 2 gram2) ≤
        C₁ * (2 : ℝ) ^ 2 * Real.log (Real.log (3 + (2 : ℝ))) / Real.log (3 + (2 : ℝ)) := by
  obtain ⟨C₁, hC₁, h⟩ := Counting.single_scale_bound 1 le_rfl
  have htr0 : 0 ≤ Matrix.trace gram2 := by rw [gram2_trace]; decide
  have htr : ((Matrix.trace gram2 : ℤ) : ℝ) ≤ (1 : ℝ) ^ 2 * (2 : ℝ) ^ 2 := by
    rw [gram2_trace]; norm_num
  obtain ⟨h1, h2, h3⟩ := h 2 2 le_rfl (by decide) le_rfl gram2 gram2_symm ⟨htr0, htr⟩
  exact ⟨C₁, hC₁, h1, h2, h3 gram2_rowCap⟩

/-! ### 3. Theorem 3.4: `HadamardCount.Counting.butson_cyclotomic_bound` -/

theorem example_butson_cyclotomic_bound :
    (∃ C₃ : ℝ, 0 < C₃ ∧
      logCount (cyclotomicRealizations 2 (n := 2) (identityGram 2 2)).ncard ≤
        C₃ * (2 : ℝ) ^ 2 / Real.log (3 * (2 : ℝ))) ∧
    (∃ C_B : ℝ, 0 < C_B ∧
      logCount (butsonHadamardMatrices 2 2).ncard ≤
        C_B * (2 : ℝ) ^ 2 / Real.log (3 * (2 : ℝ))) := by
  obtain ⟨C₃, hC₃, h₁⟩ := Counting.butson_cyclotomic_bound.1 2 1 le_rfl
  obtain ⟨C_B, hC_B, h₂⟩ := Counting.butson_cyclotomic_bound.2 2 le_rfl
  have hG : (complexEntries 2 (complexEmbedding 2) (identityGram 2 2)).conjTranspose =
      complexEntries 2 (complexEmbedding 2) (identityGram 2 2) := by
    rw [complexEntries_identity]
    ext i j
    by_cases hij : i = j <;> simp [Matrix.smul_apply, hij, Ne.symm]
  have hdiag : ∀ i : Fin 2,
      ((trace 2 (inc 2 (identityGram 2 2 i i)) : ℚ) : ℝ) ≤ (1 : ℝ) ^ 2 * (2 : ℝ) := by
    intro i
    have htau : trace 2 (2 : field 2) = 2 := by
      have h := Algebra.trace_algebraMap (R := ℚ) (S := field 2) (2 : ℚ)
      simp only [degree, show Nat.totient 2 = 1 by decide, one_smul] at h
      exact_mod_cast h
    have hii : inc 2 (identityGram 2 2 i i) = (2 : field 2) := by
      simp [identityGram, map_ofNat]
    rw [hii, htau]
    norm_num
  refine ⟨⟨C₃, hC₃, ?_⟩, ⟨C_B, hC_B, ?_⟩⟩
  · simpa only [Nat.cast_ofNat] using
      h₁ 2 2 le_rfl (by decide) le_rfl (identityGram 2 2) hG hdiag
  · simpa only [Nat.cast_ofNat] using h₂ 2 le_rfl

/-! ### 4. Definition 2.1: weak stability of integer lattices in one dimension -/

theorem example_WeaklyStable :
    WeaklyStable 1 (Submodule.span ℤ ({(1 : ℝ)} : Set ℝ)) :=
  (weaklyStableGram_iff_weaklyStable 1 _).mp
    ((weaklyStableGram_iff_covolumeLowerBound 1 _).mpr ⟨zero_lt_one, covolumeLowerBound_intSpan⟩)

theorem example_weaklyStableGram_iff_weaklyStable :
    WeaklyStableGram 1 (Submodule.span ℤ ({(1 : ℝ)} : Set ℝ)) ∧
      WeaklyStable 1 (Submodule.span ℤ ({(1 : ℝ)} : Set ℝ)) :=
  ⟨intSpan_weaklyStable, (weaklyStableGram_iff_weaklyStable 1 _).mp intSpan_weaklyStable⟩

theorem example_weaklyStable_iff_scale_inv :
    WeaklyStable 2 (Submodule.span ℤ ({(2 : ℝ)} : Set ℝ)) := by
  rw [weaklyStable_iff_scale_inv (by norm_num : (0 : ℝ) < 2)]
  rw [scale_two_intSpan]
  exact example_WeaklyStable

/-! ### 5. Lemma 2.2: `HadamardCount.LatticePoints.exists_polynomial_approximation` -/

/-- The uniform probability measure on `Bool`, giving mass `1/2` to `true` and `false`. -/
@[expose]
noncomputable def uniformBoolMeasure : Measure Bool :=
  (1 / 2 : ENNReal) • Measure.dirac true + (1 / 2 : ENNReal) • Measure.dirac false

local instance : IsProbabilityMeasure uniformBoolMeasure := by
  refine ⟨?_⟩
  simp [uniformBoolMeasure]
  exact ENNReal.inv_two_add_inv_two

private theorem uniformBoolMeasure_integrable (f : Bool → ℝ) :
    Integrable f uniformBoolMeasure :=
  ((integrable_dirac (by simp)).smul_measure (by simp)).add_measure
    ((integrable_dirac (by simp)).smul_measure (by simp))

private theorem uniformBoolMeasure_integral (f : Bool → ℝ) :
    (∫ b : Bool, f b ∂uniformBoolMeasure) = (f true + f false) / 2 := by
  have h1 : Integrable f ((1 / 2 : ENNReal) • Measure.dirac true) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  have h2 : Integrable f ((1 / 2 : ENNReal) • Measure.dirac false) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  rw [uniformBoolMeasure, integral_add_measure h1 h2,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  norm_num [ENNReal.toReal_div]
  ring

theorem example_exists_polynomial_approximation :
    ∃ P : Polynomial ℂ, P.natDegree ≤ 1 ∧
      Integrable (fun b : Bool =>
        ‖Complex.exp (((extensionSign b : ℝ) : ℂ) * Complex.I) -
          P.eval ((extensionSign b : ℝ) : ℂ)‖ ^ 2) uniformBoolMeasure ∧
      (∫ b : Bool,
        ‖Complex.exp (((extensionSign b : ℝ) : ℂ) * Complex.I) -
          P.eval ((extensionSign b : ℝ) : ℂ)‖ ^ 2 ∂uniformBoolMeasure) ≤
        Real.exp (1 * ((2 : ℝ) - 1)) * (2 : ℝ)⁻¹ ^ 2 / (1 - (2 : ℝ)⁻¹) := by
  obtain ⟨P, hdeg, hP⟩ := exists_polynomial_approximation 1 zero_lt_one 2 (by decide)
  have hmgf : ∀ u : ℝ,
      Integrable (fun b : Bool => Real.exp (u * (extensionSign b : ℝ))) uniformBoolMeasure ∧
      (∫ b : Bool, Real.exp (u * (extensionSign b : ℝ)) ∂uniformBoolMeasure) ≤
        Real.exp (1 * u ^ 2 / 2) := by
    intro u
    refine ⟨uniformBoolMeasure_integrable _, ?_⟩
    rw [uniformBoolMeasure_integral]
    have htrue : (extensionSign true : ℝ) = 1 := by simp [extensionSign]
    have hfalse : (extensionSign false : ℝ) = -1 := by simp [extensionSign]
    rw [htrue, hfalse, mul_one, mul_neg, mul_one, one_mul, ← Real.cosh_eq]
    exact Real.cosh_le_exp_half_sq u
  have herror := hP Bool uniformBoolMeasure (fun b => (extensionSign b : ℝ))
    (measurable_of_countable _) hmgf
  exact ⟨P, by omega, herror.1, herror.2 2 (by norm_num)⟩

/-! ### 6. Proposition 2.3: `card_ball_le_binomial`, `log_card_ball_le`,
    `exists_logConcave_density` -/

theorem example_card_ball_le_binomial :
    (ambientTranslateBall (⊤ : Submodule ℝ ℝ) (Submodule.span ℤ (Set.range basisTopR1))
      (0 : ℝ) (0 : ℝ) 1).ncard ≤
      2 * (1 + ballCountDegree 1).choose (ballCountDegree 1) :=
  card_ball_le_binomial (⊤ : Submodule ℝ ℝ) basisTopR1 covolumeLowerBound_basisTopR1_sub 0 0 1

theorem example_log_card_ball_le :
    Real.log (max 1 ((ambientTranslateBall (⊤ : Submodule ℝ ℝ)
      (Submodule.span ℤ (Set.range basisTopR1))
        (0 : ℝ) (0 : ℝ) 1).ncard : ℝ)) ≤
      ballCountConstant 1 * ((1 : ℝ) / (1 : ℝ) ^ 2) * Real.log (3 * 1 * (1 : ℝ) ^ 2) :=
  log_card_ball_le (⊤ : Submodule ℝ ℝ) basisTopR1 0 0 1 1 1 1 1
    zero_le_one le_rfl le_rfl covolumeLowerBound_basisTopR1_sub (by norm_num) (by norm_num)

theorem example_exists_logConcave_density :
    ∃ f : ℝ → ℝ, (∀ x, 0 < f x) ∧ ContDiff ℝ ∞ f ∧
      IsProbabilityMeasure (densityMeasure f) ∧
      Measure.map (fun x : ℝ => -x) (densityMeasure f) = densityMeasure f ∧
      (∀ x v, (2 * Real.pi / Real.exp 1) * ‖v‖ ^ 2 ≤
        iteratedFDeriv ℝ 2 (fun y => -Real.log (f y)) x ![v, v]) ∧
      (∀ x, (∑' z : basisLattice basisR1, f ((z : ℝ) + x)) =
        (volume (ZSpan.fundamentalDomain basisR1)).toReal⁻¹) := by
  have hwd : DualWeaklyStable (Submodule.span ℤ (Set.range basisR1)) := by
    rw [range_basisR1]; exact intSpan_dualWeaklyStable
  exact exists_logConcave_density basisR1 hwd

/-! ### 7. Corollary 2.4: `HadamardCount.LatticePoints.log_card_ball_le_rate` -/

theorem example_log_card_ball_le_rate :
    Real.log (max 1 ((ambientTranslateBall (⊤ : Submodule ℝ ℝ)
      (Submodule.span ℤ (Set.range basisTopR1))
        (0 : ℝ) (0 : ℝ) 1).ncard : ℝ)) ≤
      ballCountConstant 1 * ((1 : ℝ) / 1) * Real.log (3 * 1 * (1 : ℝ) ^ 2) :=
  log_card_ball_le_rate (⊤ : Submodule ℝ ℝ) basisTopR1 0 0 1 1 1 1 1
    zero_le_one le_rfl le_rfl covolumeLowerBound_basisTopR1_sub (by norm_num) (by norm_num)

/-! ### 8. Proposition 4.1: `singular_gram_lower_bound` and `trace_cap_lower_bound` -/

theorem example_singular_gram_lower_bound :
    ∃ n : ℕ, ∃ (hcols : singularB n + singularM n = n)
      (F : Matrix (Fin n) (Fin (singularB n)) ℤ)
      (p : Fin n → Fin (singularR n))
      (G : Matrix (Fin n) (Fin n) ℤ),
      G.IsSymm ∧ intRank G < n ∧ 1 ≤ (signBlockRealizations hcols F p G).ncard ∧
      (∀ H ∈ signBlockRealizations hcols F p G, Function.Injective H) := by
  obtain ⟨c, hc, n₀, h⟩ := singular_gram_lower_bound
  obtain ⟨hcols, F, p, _Q, G, _, _, _, _, _, hsymm, ⟨hrank, _⟩, hcard, hrows⟩ :=
    h (max n₀ 2) (le_max_left _ _)
  have hn2 : (2 : ℝ) ≤ (max n₀ 2 : ℕ) := by exact_mod_cast le_max_right n₀ 2
  have hlog : 0 < Real.log ((max n₀ 2 : ℕ) : ℝ) := Real.log_pos (by linarith)
  have hexp : 0 ≤ c * ((max n₀ 2 : ℕ) : ℝ) ^ 2 / Real.log ((max n₀ 2 : ℕ) : ℝ) := by
    positivity
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (c * ((max n₀ 2 : ℕ) : ℝ) ^ 2 / Real.log ((max n₀ 2 :
    ℕ) : ℝ)) :=
    Real.one_le_rpow (by norm_num) hexp
  have hcard1 : (1 : ℝ) ≤ ((signBlockRealizations hcols F p G).ncard : ℝ) := h1.trans hcard
  exact ⟨max n₀ 2, hcols, F, p, G, hsymm, hrank, by exact_mod_cast hcard1, hrows⟩

theorem example_trace_cap_lower_bound :
    ∃ n : ℕ, ∃ (G₀ : Matrix (Fin (traceCapS n)) (Fin (traceCapS n)) ℤ)
      (G : Matrix (Fin n) (Fin n) ℤ),
      G = padGram G₀ ∧ G.IsSymm ∧ intRank G = traceCapS n ∧ G.trace ≤ (n : ℤ) ^ 2 ∧
      1 ≤ (realizations n n G).ncard := by
  obtain ⟨n₀, h⟩ := trace_cap_lower_bound
  obtain ⟨G₀, G, hpad, hsymm, hrank, _, htrle, hcard⟩ :=
    h (max n₀ 3) (le_max_left _ _)
  have hn3 : (3 : ℝ) ≤ (max n₀ 3 : ℕ) := by exact_mod_cast le_max_right n₀ 3
  have hlog : 0 < Real.log ((max n₀ 3 : ℕ) : ℝ) := Real.log_pos (by linarith)
  have harg : 0 ≤ (1 / 80 : ℝ) * ((max n₀ 3 : ℕ) : ℝ) ^ 2 *
      (Real.log (Real.log ((max n₀ 3 : ℕ) : ℝ))) ^ 2 / Real.log ((max n₀ 3 : ℕ) : ℝ) :=
        by positivity
  have h1 : (1 : ℝ) ≤ ((realizations (max n₀ 3) (max n₀ 3) G).ncard : ℝ) :=
    (Real.one_le_exp harg).trans hcard
  exact ⟨max n₀ 3, G₀, G, hpad, hsymm, hrank, htrle, by exact_mod_cast h1⟩

/-! ### 9. Lemma 4.2: `good_extension_count` -/

theorem example_good_extension_count :
    let n := 10 ^ 32
    let A : Matrix (Fin 1) (Fin n) ℤ := Matrix.of (fun _ _ => 1)
    ((6 / 25 : ℝ) * (2 : ℝ) ^ n * (8 / (Real.pi * (n : ℝ))) ^ (((1 : ℕ) : ℝ) / 2) *
      Real.exp (-(1 / 2 : ℝ) * ((1 : ℕ) : ℝ) ^ 2 / (n : ℝ)) ≤ (extensionCount A : ℝ)) :=
        by
  intro n A
  let nets := supportedNetsExist n 1
  have hdiv : 4 ∣ n := ⟨25 * 10 ^ 30, by norm_num [n]⟩
  have hA : IsPartialHadamard 1 n A := by
    refine ⟨fun _ _ => Or.inl rfl, ?_⟩
    ext i j
    fin_cases i; fin_cases j
    simp [A, Matrix.mul_apply]
  have hNorm : firstRowOnes (by decide : 0 < 1) A := fun _ => rfl
  have hNetSum : NetSumLe nets A := by
    unfold NetSumLe
    rw [netSum_one nets A]
    apply Real.one_le_exp
    have hlg : 0 ≤ Real.log netSumGrowth := by
      apply Real.log_nonneg; norm_num [netSumGrowth]
    have hmax : (0 : ℝ) ≤ ((max 1 10 : ℕ) : ℝ) := by positivity
    have : 0 ≤ (Real.log netSumGrowth + 1) * ((max 1 10 : ℕ) : ℝ) :=
      mul_nonneg (by linarith) hmax
    simpa using this
  have hPhase : PhaseSumGe A := phaseSumGe_firstRow A hNorm
  have hGood : IsGood nets A := ⟨hNetSum, hPhase⟩
  exact (good_extension_count A le_rfl (by decide) le_rfl hdiv
    one_le_cStar_mul_1e32_div_log hA hNorm nets hGood).1

/-! ### 10. Lemma 4.3: `stopped_process_survival` -/

theorem example_stopped_process_survival :
    let n := 10 ^ 32
    let nets := supportedNetsExist n 1
    (∀ (k : ℕ) (p : Path (Row n) k), (rowProcess nets).alive k p →
      ((rowProcess nets).choices k p).Nonempty) ∧
    (∑ k ∈ Finset.range (1 + 1), lost (rowProcess nets).stopped k) ≤ 1 / 2 := by
  intro n nets
  exact stopped_process_survival le_rfl ⟨25 * 10 ^ 30, by norm_num [n]⟩ le_rfl
    one_le_cStar_mul_1e32_div_log nets

/-! ### 11. Theorem 4.4 and Remark 4.5: partial Hadamard matrices, entropy and Davis's
    asymptotics -/

theorem example_partial_hadamard_count :
    partialHadamardCount 2 3 = 0 ∧
    partialHadamardCount 3 6 = 0 ∧
    (∃ cₛ Cₛ : ℝ, 0 < cₛ ∧ 0 < Cₛ ∧ ∃ n : ℕ, 4 ∣ n ∧ 1 ≤ n ∧
      (1 : ℝ) ≤ cₛ * (n : ℝ) / Real.log (n : ℝ) ∧
      (2 : ℝ) ^ ((n : ℝ) - Cₛ * (1 + 1 / (n : ℝ))) ≤ (partialHadamardCount 1 n : ℝ)) ∧
    (∃ C : ℝ, 0 < C ∧
      Real.log (((max 1 (partialHadamardCount 2 2)) : ℕ) : ℝ) ≤
        C * (2 : ℝ) ^ 2 / Real.log (3 * (2 : ℝ))) ∧
    Tendsto (fun i : ℕ => partialHadamardEntropy (i + 1) (i + 1)) atTop (𝓝 0) := by
  have h1 := partial_hadamard_count.1
  obtain ⟨cₛ, Cₛ, hcₛ, _, hCₛ, h2, _⟩ := partial_hadamard_count.2.1
  obtain ⟨C, hC, h3a⟩ := partial_hadamard_count.2.2.1
  let m : ℕ := ⌈(1 / cₛ) ^ 2⌉₊ + 1
  let n : ℕ := 4 * m
  have hn4 : 4 ≤ n := by dsimp [n, m]; omega
  have hnr : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hlog_le : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
    have h1' : Real.log (Real.sqrt (n : ℝ)) ≤ Real.sqrt (n : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos hsqrt_pos
    calc Real.log (n : ℝ)
        = Real.log (Real.sqrt (n : ℝ) ^ 2) := by rw [Real.sq_sqrt (by linarith)]
      _ = 2 * Real.log (Real.sqrt (n : ℝ)) := by rw [Real.log_pow]; norm_num
      _ ≤ 2 * Real.sqrt (n : ℝ) := by linarith
  have h2div : (2 / cₛ) ^ 2 ≤ (n : ℝ) := by
    have hm : (1 / cₛ) ^ 2 ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    have hn_eq : (n : ℝ) = 4 * (m : ℝ) := by dsimp [n]; push_cast; ring
    rw [hn_eq]
    nlinarith [show (2 / cₛ) ^ 2 = 4 * (1 / cₛ) ^ 2 by ring]
  have hcs_sqrt : 2 ≤ cₛ * Real.sqrt (n : ℝ) := by
    have hle : 2 / cₛ ≤ Real.sqrt (n : ℝ) := Real.le_sqrt_of_sq_le h2div
    have := mul_le_mul_of_nonneg_left hle hcₛ.le
    rwa [mul_div_cancel₀ _ hcₛ.ne'] at this
  have hlog_cs : Real.log (n : ℝ) ≤ cₛ * (n : ℝ) := by
    have hmul : 2 * Real.sqrt (n : ℝ) ≤ cₛ * Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
      mul_le_mul_of_nonneg_right hcs_sqrt hsqrt_pos.le
    rw [mul_assoc, Real.mul_self_sqrt (by linarith)] at hmul
    exact hlog_le.trans hmul
  have hratio : (1 : ℝ) ≤ cₛ * (n : ℝ) / Real.log (n : ℝ) :=
    (le_div_iff₀ hlog_pos).mpr (by linarith)
  have hlow := h2 n 1 ⟨m, rfl⟩ le_rfl (by simpa using hratio)
  have hexp_eq :
      ((1 : ℕ) : ℝ) * (n : ℝ) -
        (((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) - 1) / 4) * Real.logb 2 (Real.pi * (n : ℝ) / 8) -
        Cₛ * (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) ^ 3 / (n : ℝ)) =
      (n : ℝ) - Cₛ * (1 + 1 / (n : ℝ)) := by
    push_cast; ring
  rw [hexp_eq] at hlow
  have hdiag_lim : Tendsto (fun i : ℕ => partialHadamardEntropy (i + 1) (i + 1)) atTop (𝓝 0) := by
    apply partial_hadamard_count.2.2.2
      (n := fun i => i + 1) (t := fun i => i + 1) (tendsto_add_atTop_nat 1)
    · exact Eventually.of_forall fun i => ⟨by omega, le_rfl⟩
    · have hrate_eq : (fun i : ℕ => heightRate (i + 1) (i + 1)) =
          fun i : ℕ => Real.log ((i + 1 : ℕ) : ℝ) := by
        funext i
        unfold heightRate
        have hpos : ((i + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        exact mul_div_cancel_left₀ _ hpos
      rw [hrate_eq]
      exact Real.tendsto_log_atTop.comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  exact ⟨(h1 3).1 (by decide), (h1 6).2 3 le_rfl (by decide),
    ⟨cₛ, Cₛ, hcₛ, hCₛ, n, ⟨m, rfl⟩, by omega, hratio, hlow⟩,
    ⟨C, hC, h3a 2 2 (by decide) le_rfl⟩, hdiag_lim⟩

theorem example_entropy_tendsto_one_of_power_height :
    Tendsto (fun i : ℕ => partialHadamardEntropy 1 (4 * (i + 1))) atTop (𝓝 1) := by
  have hn : Tendsto (fun i : ℕ => 4 * (i + 1)) atTop atTop :=
    Filter.tendsto_atTop_mono (fun i => show i ≤ 4 * (i + 1) by omega) tendsto_id
  have h4 : ∀ᶠ i : ℕ in atTop, 4 ∣ 4 * (i + 1) :=
    Filter.Eventually.of_forall (fun i => ⟨i + 1, rfl⟩)
  have ht : ∀ᶠ _ : ℕ in atTop, 1 ≤ (1 : ℕ) :=
    Filter.Eventually.of_forall (fun _ => le_rfl)
  have hpow : ∀ᶠ i : ℕ in atTop, ((1 : ℕ) : ℝ) ≤ ((4 * (i + 1) : ℕ) :
    ℝ) ^ (1 - (1 / 2 : ℝ)) := by
    refine Filter.Eventually.of_forall (fun i => ?_)
    have h1 : (1 : ℝ) ≤ ((4 * (i + 1) : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ 4 * (i + 1) by omega)
    simpa using Real.one_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 1 - (1 / 2 : ℝ))
  exact entropy_tendsto_one_of_power_height hn h4 ht (by norm_num) hpow

/-- For `u ≥ 16`, the square term `32 * u²` is at most `2 ^ u`. -/
private theorem sq_mul_32_le_two_pow (u : ℕ) (hu : 16 ≤ u) : 32 * u ^ 2 ≤ 2 ^ u := by
  induction u, hu using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : 32 * (k + 1) ^ 2 ≤ 2 * (32 * k ^ 2) := by nlinarith
    calc 32 * (k + 1) ^ 2 ≤ 2 * (32 * k ^ 2) := hstep
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by ring

private theorem s_le_davisReferenceCount (t s : ℕ) (ht : 2 ≤ t) (hsize :
    (100 : ℝ) * (t : ℝ) ^ 3 ≤ (s : ℝ)) :
    (s : ℝ) ≤ davisReferenceCount t (4 * s) := by
  have hs_nat : 100 * t ^ 3 ≤ s := by exact_mod_cast hsize
  have ht0 : 0 < t := by omega
  have ht3 : 0 < t ^ 3 := pow_pos ht0 3
  have hs0 : 0 < s := by omega
  let u : ℕ := s / t
  have hu_ge : 100 * t ^ 2 ≤ u := by
    dsimp [u]
    rw [Nat.le_div_iff_mul_le ht0]
    nlinarith
  have hu16 : 16 ≤ u := by nlinarith
  have ht_le_u : t ≤ u := by nlinarith
  have hs_le_tu : s ≤ t * (u + 1) := by
    have hlt := Nat.lt_mul_div_succ s ht0
    have heq : t * (u + 1) = t * u + t := by ring
    dsimp [u] at heq ⊢
    omega
  have h32s_nat : 32 * s ≤ 2 ^ (u + 1) := by
    have h1 : 32 * s ≤ 32 * (u + 1) ^ 2 := by nlinarith
    exact h1.trans (sq_mul_32_le_two_pow (u + 1) (by omega))
  have h32s : 8 * Real.pi * (s : ℝ) ≤ (2 : ℝ) ^ (u + 1) := by
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have hspos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs0
    have h32r : (32 : ℝ) * (s : ℝ) ≤ (2 : ℝ) ^ (u + 1) := by exact_mod_cast h32s_nat
    nlinarith
  let d : ℕ := t.choose 2
  have hd_le : 2 * d ≤ t ^ 2 := by
    dsimp [d]
    have hdiv : 2 ∣ t * (t - 1) := Nat.two_dvd_mul_sub_one t
    rw [Nat.choose_two_right, Nat.mul_div_cancel' hdiv]
    nlinarith [Nat.sub_le t 1]
  have hexp_nat : (u + 1) * (d + 1) ≤ 4 * t * s + 2 * d - t + 1 := by
    have hut : u * t ≤ s := Nat.div_mul_le_self s t
    have hdu : (u + 1) * (d + 1) ≤ 2 * u * (t ^ 2) := by nlinarith
    have hts : 2 * u * t ^ 2 ≤ 2 * t * s := by nlinarith
    have htl : t ≤ t * s := by nlinarith
    have h4 : (u + 1) * (d + 1) ≤ 3 * t * s := by nlinarith
    have h34 : 3 * t * s + t ≤ 4 * t * s + 2 * d := by nlinarith
    omega
  have h8pi_ge1 : (1 : ℝ) ≤ 8 * Real.pi * (s : ℝ) := by
    have : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs0
    nlinarith
  have hpow_le : (8 * Real.pi * (s : ℝ)) ^ ((d : ℝ) / 2) ≤ ((2 : ℝ) ^ (u + 1)) ^ d := by
    have hd_half : (d : ℝ) / 2 ≤ (d : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) d]
    calc (8 * Real.pi * (s : ℝ)) ^ ((d : ℝ) / 2)
        ≤ (8 * Real.pi * (s : ℝ)) ^ (d : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h8pi_ge1 hd_half
      _ = (8 * Real.pi * (s : ℝ)) ^ d := Real.rpow_natCast _ d
      _ ≤ ((2 : ℝ) ^ (u + 1)) ^ d := pow_le_pow_left₀ (by linarith) h32s d
  have hs_le_pow : (s : ℝ) ≤ (2 : ℝ) ^ (u + 1) := by
    have : (32 : ℝ) * (s : ℝ) ≤ (2 : ℝ) ^ (u + 1) := by exact_mod_cast h32s_nat
    have : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
    linarith
  have hprod : (s : ℝ) * (8 * Real.pi * (s : ℝ)) ^ ((d : ℝ) / 2) ≤
      (2 : ℝ) ^ (4 * t * s + 2 * d - t + 1) := by
    calc (s : ℝ) * (8 * Real.pi * (s : ℝ)) ^ ((d : ℝ) / 2)
        ≤ (2 : ℝ) ^ (u + 1) * ((2 : ℝ) ^ (u + 1)) ^ d :=
          mul_le_mul hs_le_pow hpow_le (by positivity) (by positivity)
      _ = (2 : ℝ) ^ ((u + 1) * (d + 1)) := by
          rw [← pow_mul, ← pow_add]; congr 1; ring
      _ ≤ (2 : ℝ) ^ (4 * t * s + 2 * d - t + 1) :=
          pow_le_pow_right₀ (by norm_num) hexp_nat
  unfold davisReferenceCount
  have h2pi4s : 2 * Real.pi * ((4 * s : ℕ) : ℝ) = 8 * Real.pi * (s : ℝ) := by push_cast; ring
  rw [h2pi4s, show -((t.choose 2 : ℕ) : ℝ) / 2 = -((d : ℝ) / 2) by dsimp [d]; ring,
    Real.rpow_neg (by linarith), ← div_eq_mul_inv,
    le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _)]
  have h4ts : t * (4 * s) + 2 * t.choose 2 - t + 1 = 4 * t * s + 2 * d - t + 1 := by
    dsimp [d]; ring_nf
  rw [h4ts]
  exact hprod

/-- A function of `t` and `n` that satisfies the hypotheses `DavisExpansion` and
`DavisUniform` of the change of normalization in Remark 4.5. -/
@[expose]
noncomputable def davisExampleCount (t n : ℕ) : ℕ :=
  ⌊davisReferenceCount t n * (1 - (t.choose 3 : ℝ) / (2 * (n : ℝ)))⌋₊

private theorem choose3_le_cube (t : ℕ) : (t.choose 3 : ℝ) ≤ (t : ℝ) ^ 3 := by
  have h : t.choose 3 ≤ t ^ 3 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    exact (Nat.div_le_self _ _).trans (Nat.descFactorial_le_pow t 3)
  exact_mod_cast h

private theorem davisExampleCount_ratio_diff (t s : ℕ) (ht : 2 ≤ t) (hs : 1 ≤ s)
    (hsize : (100 : ℝ) * (t : ℝ) ^ 3 ≤ (s : ℝ)) :
    |(davisExampleCount t (4 * s) : ℝ) / davisReferenceCount t (4 * s) -
      (1 - (t.choose 3 : ℝ) / (8 * (s : ℝ)))| ≤ 1 / davisReferenceCount t (4 * s) := by
  have hscale : (s : ℝ) ≤ davisReferenceCount t (4 * s) := s_le_davisReferenceCount t s ht hsize
  have hspos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hscale_pos : 0 < davisReferenceCount t (4 * s) := lt_of_lt_of_le hspos hscale
  have hch : (t.choose 3 : ℝ) / (8 * (s : ℝ)) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have := choose3_le_cube t
    linarith
  have htarget_nonneg : 0 ≤ davisReferenceCount t (4 * s) * (1 - (t.choose 3 :
    ℝ) / (8 * (s : ℝ))) :=
    mul_nonneg hscale_pos.le (by linarith)
  have h24s : 2 * ((4 * s : ℕ) : ℝ) = 8 * (s : ℝ) := by push_cast; ring
  have hfloor_le : ((davisExampleCount t (4 * s) : ℕ) : ℝ) ≤
      (1 - (t.choose 3 : ℝ) / (8 * (s : ℝ))) * davisReferenceCount t (4 * s) := by
    unfold davisExampleCount
    rw [h24s, mul_comm]
    rw [mul_comm] at htarget_nonneg
    exact Nat.floor_le htarget_nonneg
  have hfloor_gt : (1 - (t.choose 3 : ℝ) / (8 * (s : ℝ))) * davisReferenceCount t (4 * s) - 1 <
      ((davisExampleCount t (4 * s) : ℕ) : ℝ) := by
    unfold davisExampleCount
    rw [h24s, mul_comm]
    linarith [Nat.lt_floor_add_one (davisReferenceCount t (4 * s) * (1 - (t.choose 3 :
      ℝ) / (8 * (s : ℝ))))]
  have hupper : (davisExampleCount t (4 * s) : ℝ) / davisReferenceCount t (4 * s) ≤
      1 - (t.choose 3 : ℝ) / (8 * (s : ℝ)) := (div_le_iff₀ hscale_pos).mpr hfloor_le
  have hlower : (1 - (t.choose 3 : ℝ) / (8 * (s : ℝ))) - 1 / davisReferenceCount t (4 * s) ≤
      (davisExampleCount t (4 * s) : ℝ) / davisReferenceCount t (4 * s) := by
    rw [le_div_iff₀ hscale_pos]
    have hmul : ((1 - (t.choose 3 : ℝ) / (8 * (s : ℝ))) - 1 / davisReferenceCount t (4 * s)) *
        davisReferenceCount t (4 * s) =
        (1 - (t.choose 3 : ℝ) / (8 * (s : ℝ))) * davisReferenceCount t (4 * s) - 1 := by
      field_simp [hscale_pos.ne']
    linarith
  have hposinv : 0 ≤ 1 / davisReferenceCount t (4 * s) := by positivity
  rw [abs_le]
  constructor <;> linarith

theorem davisExampleCount_expansion : DavisExpansion davisExampleCount := by
  refine ⟨100, 1, 1, 2, by norm_num, zero_lt_one, zero_lt_one, le_rfl, ?_⟩
  intro t s ht hs hsize
  have hscale : (s : ℝ) ≤ davisReferenceCount t (4 * s) := s_le_davisReferenceCount t s ht hsize
  have hspos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have habs := davisExampleCount_ratio_diff t s ht hs hsize
  have hinv_le : 1 / davisReferenceCount t (4 * s) ≤ (t : ℝ) ^ 2 / (s : ℝ) := by
    have h1 : 1 / davisReferenceCount t (4 * s) ≤ 1 / (s : ℝ) :=
      one_div_le_one_div_of_le hspos hscale
    have ht1 : (1 : ℝ) ≤ (t : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      nlinarith
    exact h1.trans (div_le_div_of_nonneg_right ht1 hspos.le)
  have herr : (t : ℝ) ^ 2 / (s : ℝ) ≤ 1 * davisError 1 t s := by
    unfold davisError
    have ha : (0 : ℝ) ≤ (t : ℝ) ^ ((5 : ℝ) / 2) / (s : ℝ) ^ ((3 : ℝ) / 2) := by
      positivity
    have hb : (0 : ℝ) ≤ (t : ℝ) ^ 6 / (s : ℝ) ^ 2 := by positivity
    have hc : (0 : ℝ) ≤ Real.exp (-1 * (t : ℝ) ^ 2) := (Real.exp_pos _).le
    linarith
  exact habs.trans (hinv_le.trans herr)

theorem davisExampleCount_uniform : DavisUniform davisExampleCount := by
  intro ε hε
  refine ⟨max 100 (2 / ε), by positivity, ?_⟩
  intro t s ht hs hsize
  have h100 : (100 : ℝ) * (t : ℝ) ^ 3 ≤ (s : ℝ) :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans hsize
  have h2eps : (2 / ε) * (t : ℝ) ^ 3 ≤ (s : ℝ) :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans hsize
  have hscale : (s : ℝ) ≤ davisReferenceCount t (4 * s) := s_le_davisReferenceCount t s ht h100
  have hspos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hdiff1 : |(davisExampleCount t (4 * s) : ℝ) / davisReferenceCount t (4 * s) -
      (1 - (t.choose 3 : ℝ) / (8 * (s : ℝ)))| ≤ 1 / (s : ℝ) :=
    (davisExampleCount_ratio_diff t s ht hs h100).trans (one_div_le_one_div_of_le hspos hscale)
  have htri : |(davisExampleCount t (4 * s) : ℝ) / davisReferenceCount t (4 * s) - 1| ≤
      1 / (s : ℝ) + (t.choose 3 : ℝ) / (8 * (s : ℝ)) := by
    have hsplit : (davisExampleCount t (4 * s) : ℝ) / davisReferenceCount t (4 * s) - 1 =
        ((davisExampleCount t (4 * s) : ℝ) / davisReferenceCount t (4 * s) -
          (1 - (t.choose 3 : ℝ) / (8 * (s : ℝ)))) - (t.choose 3 : ℝ) / (8 * (s : ℝ)) := by
            ring
    rw [hsplit]
    have hab := abs_sub ((davisExampleCount t (4 * s) : ℝ) / davisReferenceCount t (4 * s) -
          (1 - (t.choose 3 : ℝ) / (8 * (s : ℝ)))) ((t.choose 3 : ℝ) / (8 * (s : ℝ)))
    have hnonneg : 0 ≤ (t.choose 3 : ℝ) / (8 * (s : ℝ)) := by positivity
    rw [abs_of_nonneg hnonneg] at hab
    linarith
  have ht3_ge1 : (1 : ℝ) ≤ (t : ℝ) ^ 3 := by
    have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have hsq : (4 : ℝ) ≤ (t : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hmul : (2 : ℝ) * (t : ℝ) ^ 3 ≤ ε * (s : ℝ) := by
    have hstep := mul_le_mul_of_nonneg_left h2eps hε.le
    have hlhs : ε * (2 / ε * (t : ℝ) ^ 3) = 2 * (t : ℝ) ^ 3 := by field_simp [hε.ne']
    linarith
  have hch := choose3_le_cube t
  have h1 : 1 / (s : ℝ) + (t.choose 3 : ℝ) / (8 * (s : ℝ)) ≤ (9 / 8 : ℝ) * (t :
    ℝ) ^ 3 / (s : ℝ) := by
    have hnum : (1 : ℝ) + (t.choose 3 : ℝ) / 8 ≤ (9 / 8 : ℝ) * (t : ℝ) ^ 3 := by linarith
    have hdiv := div_le_div_of_nonneg_right hnum hspos.le
    have hlhs : (1 + (t.choose 3 : ℝ) / 8) / (s : ℝ) = 1 / (s : ℝ) + (t.choose 3 :
      ℝ) / (8 * (s : ℝ)) := by
      field_simp [hspos.ne']
    linarith
  have h2 : (9 / 8 : ℝ) * (t : ℝ) ^ 3 / (s : ℝ) < ε := by
    rw [div_lt_iff₀ hspos]
    nlinarith
  exact lt_of_le_of_lt htri (lt_of_le_of_lt h1 h2)

theorem example_davis_expansion_normalized :
    (DavisExpansion partialHadamardCount →
      DavisExpansionInColumns partialHadamardCount) ∧
    (DavisExpansion davisExampleCount ∧ DavisExpansionInColumns davisExampleCount) :=
  ⟨davis_expansion_normalized,
    davisExampleCount_expansion,
    davisExpansionInColumns_of_davisExpansion davisExampleCount davisExampleCount_expansion⟩

theorem example_davis_uniform_normalized :
    (DavisUniform partialHadamardCount →
      DavisUniformInColumns partialHadamardCount) ∧
    (DavisUniform davisExampleCount ∧ DavisUniformInColumns davisExampleCount) :=
  ⟨davis_uniform_normalized,
    davisExampleCount_uniform,
    davisUniformInColumns_of_davisUniform davisExampleCount davisExampleCount_uniform⟩

/-! ### 12. Theorem 5.1 on the listing machine -/

open Listing.Machine in
/-- The machine halts on the Gram of the order-two Hadamard matrix, writes its record once,
and satisfies the space bound. -/
theorem example_listing_theorem :
    ∃ (R : Program) (Pspace : MvPolynomial (Fin 3) ℕ) (k : ℕ),
      HaltsAt R (inputArray 2 .sign none gram2) k ∧
      (records R (inputArray 2 .sign none gram2) k).Nodup ∧
      rowMajor hadamardMatrix2 ∈ records R (inputArray 2 .sign none gram2) k ∧
      peakSpace R (inputArray 2 .sign none gram2) (inputSize 2) k ≤
        MvPolynomial.eval ![2, 2, gramBits gram2] Pspace := by
  have hsol : hadamardMatrix2 ∈ boundedRealizations .sign none gram2 :=
    ⟨hadamardMatrix2_gram, fun i j => ⟨hadamardMatrix2_sign i j, trivial⟩⟩
  obtain ⟨R, _, Pspace, hcorrect, hspace, _⟩ := listing_theorem
  obtain ⟨k, hk, hnodup, hmem⟩ := hcorrect 2 2 gram2 .sign none
  exact ⟨R, Pspace, k, hk, hnodup, (hmem _).mpr ⟨hadamardMatrix2, hsol, rfl⟩,
    by simpa [boundBits] using hspace 2 2 gram2 .sign none k hk⟩

open Listing.Machine in
/-- The time polynomial has the stated value at one and gives the explicit run bound
on the order-two Hadamard Gram with no entry bound. -/
theorem example_listing_time_polynomial :
    ∃ (P : MvPolynomial (Fin 3) ℕ) (k : ℕ),
      MvPolynomial.eval ![1, 1, 1] P = 15629016235066367666187 ∧
      HaltsAt listingProgram (inputArray 2 .sign none gram2) k ∧
      time listingProgram (inputArray 2 .sign none gram2) k ≤
        (2 * clippedBound .sign none gram2 + 1) ^ 2 * realizationMax 2 .sign none gram2 *
          MvPolynomial.eval ![2, 2, gramBits gram2] P := by
  obtain ⟨P, _, hone, _, _, explicitTime⟩ := listing_time_polynomial
  obtain ⟨k, hk, _, _, _⟩ := listing_refines 2 2 gram2 .sign none
  exact ⟨P, k, hone, hk, by
    simpa only [show boundTerm (none : Option ℕ) = 0 from rfl, Nat.add_zero]
      using explicitTime 2 2 gram2 .sign none k hk⟩

/-! ### 13. Section 3.3: weighing matrices, conference matrices and designs -/

theorem example_weighing_matrix_count_bound :
    hadamardMatrix2 ∈ Counting.weighingMatrices 2 2 ∧
    ∃ C : ℝ, 0 < C ∧
      logCount (Counting.weighingMatrices 2 2).ncard ≤
        C * (2 : ℝ) ^ 2 / Real.log (3 * (2 : ℝ)) := by
  have hw : hadamardMatrix2 ∈ Counting.weighingMatrices 2 2 := by
    refine ⟨hadamardMatrix2_gram, fun i j => ?_, fun i => ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [hadamardMatrix2, Counting.ternaryEntry]
    · fin_cases i <;> decide
  obtain ⟨C, hC, h⟩ := Counting.weighing_matrix_count_bound
  exact ⟨hw, C, hC, h 2 (by decide) 2⟩

/-- The order-two conference matrix `[[0, 1], [1, 0]]`. -/
@[expose]
def conf2 : ZMat 2 2 := !![0, 1; 1, 0]

theorem example_conference_matrix_count_bound :
    conf2 ∈ Counting.conferenceMatrices 2 ∧
    ∃ C : ℝ, 0 < C ∧
      logCount (Counting.conferenceMatrices 2).ncard ≤
        C * (2 : ℝ) ^ 2 / Real.log (3 * (2 : ℝ)) := by
  have hc : conf2 ∈ Counting.conferenceMatrices 2 := by
    refine ⟨?_, fun i j => ?_, fun i => ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [rowGram, conf2, Matrix.mul_apply, Fin.sum_univ_two]
    · fin_cases i <;> fin_cases j <;> simp [conf2, Counting.ternaryEntry]
    · fin_cases i <;> simp [conf2]
  obtain ⟨C, hC, h⟩ := Counting.conference_matrix_count_bound
  exact ⟨hc, C, hC, h 2 (by decide)⟩

/-- The symmetric `(3, 2, 1)` design on `Fin 3`. -/
@[expose]
def design3 : Finset (Finset (Fin 3)) :=
  {{0, 1}, {0, 2}, {1, 2}}

theorem example_symmetric_design_count_bound :
    design3 ∈ Counting.pointLabelledSymmetricDesigns 3 ∧
    ∃ C : ℝ, 0 < C ∧
      logCount (Counting.pointLabelledSymmetricDesigns 3).ncard / Real.log 2 ≤
        C * (3 : ℝ) ^ 2 / Real.log (3 : ℝ) := by
  have hd : design3 ∈ Counting.pointLabelledSymmetricDesigns 3 := by
    refine ⟨by decide, 2, 1, le_rfl, by decide, by decide, ?_⟩
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [design3] <;> decide
  obtain ⟨C, hC, h⟩ := Counting.symmetric_design_count_bound
  exact ⟨hd, C, hC, h 3 (by decide)⟩

theorem example_incidence_matrix_count_bound :
    (1 : ZMat 2 2) ∈ Counting.designIncidenceMatrices 2 ∧
    ∃ C : ℝ, 0 < C ∧
      logCount (Counting.designIncidenceMatrices 2).ncard / Real.log 2 ≤
        C * (2 : ℝ) ^ 2 / Real.log (2 : ℝ) := by
  have hi : (1 : ZMat 2 2) ∈ Counting.designIncidenceMatrices 2 := by
    refine ⟨fun i j => by fin_cases i <;> fin_cases j <;> simp, 1, 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rowGram, Counting.incidenceGram, Matrix.mul_apply, Fin.sum_univ_two]
  obtain ⟨C, hC, h⟩ := Counting.incidence_matrix_count_bound
  exact ⟨hi, C, hC, h 2 le_rfl⟩

open Listing.Machine in
/-- The one-row, one-column sign instance with Gram `[1]`. -/
@[expose]
def unitSignInstance : Instance :=
  ⟨1, 1, !![1], .sign, none⟩

private theorem unitSignInstance_rows_pos :
    0 < (Listing.Machine.initializedRoute unitSignInstance).rows := by
  unfold Listing.Machine.initializedRoute
  cases h : unitSignInstance.elimination.plan with
  | none => decide
  | some P =>
    change 0 < P.r
    have hc := Listing.Elimination.certifiedPlan_sound h
    by_contra h0
    have hr : P.r = 0 := by omega
    have hsum := hc.2.2.2 ⟨0, by decide⟩ ⟨0, by decide⟩
    have hzero :
        (∑ a : Fin P.r, P.coeff ⟨0, by decide⟩ a * unitSignInstance.G (P.row a) ⟨0, by decide⟩) =
          0 := by
      have : IsEmpty (Fin P.r) := by rw [hr]; infer_instance
      exact Finset.sum_eq_zero fun a _ => (IsEmpty.false a).elim
    rw [hzero] at hsum
    have hden : 0 < P.den := hc.1
    change P.den * 1 = 0 at hsum
    omega

private theorem route_empty_passes {x : Listing.Machine.Instance}
    (r : Listing.Machine.Route x) (hdiag : ∀ i, 0 ≤ x.G i i) :
    prefixTestPasses r.E x.n x.D r.gram [] = true := by
  rw [prefixTestPasses_eq]
  apply decide_eq_true
  refine ⟨Nat.zero_le _, ?_, fun i hi => by simp at hi, fun i _ hi => by simp at hi⟩
  cases r with
  | full => intro i; exact hdiag i
  | pivot P => intro i; exact hdiag (P.row i)

open Listing.Machine in
/-- On the one-row, one-column sign Gram `[1]`, the initialized program halts and
starts a unique row scan at the empty prefix, with its full trace. -/
theorem example_listing_initialized_row_scans :
    let r := initializedRoute unitSignInstance
    ∃ k, HaltsAt listingProgram unitSignInstance.input k ∧
      InitializedRowScans r k ∧
      ∃! j, j < k ∧ ScanEntry r [] (configAt listingProgram unitSignInstance.input j) := by
  intro r
  obtain ⟨k, halt, scans⟩ := listing_initialized_row_scans unitSignInstance
  have hd : nonnegative unitSignInstance.G = true := by decide
  rw [ite_eq_left hd] at scans
  have hpass : prefixTestPasses r.E 1 .sign r.gram [] = true :=
    route_empty_passes r (fun i => by
      have h0 : i = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
      rw [h0]; decide)
  exact ⟨k, halt, scans, scans.2 [] unitSignInstance_rows_pos (by simp) hpass⟩

open Listing.Machine in
/-- On the one-row, one-column sign Gram `[1]`, the initialized run reaches a prepared
scan entry for the empty prefix, and `listing_row_scan` gives its direct-child trace
and return restoration. -/
theorem example_listing_row_scan :
    let r := initializedRoute unitSignInstance
    ∃ (j : ℕ) (hj : 0 < r.rows),
      let c := configAt listingProgram unitSignInstance.input j
      ScanEntry r [] c ∧
      ListingRowScanAt unitSignInstance.input r.bodyAt 1 r.stack 0 r.E
        (r.gram ⟨0, hj⟩ ⟨0, hj⟩) c (ScanTrace.ChildEntry r [])
        (fun c' => SearchState r [] c' ∧ KeepsPrefix r [] c c') := by
  intro r
  obtain ⟨_, _, _, ⟨j, ⟨_, entry⟩, _⟩⟩ := example_listing_initialized_row_scans
  have hj : 0 < r.rows := entry.2.2.2
  exact ⟨j, hj, entry,
    listing_row_scan unitSignInstance r [] _ entry.1 entry.2.1 entry.2.2.1 hj⟩

open Listing.Machine in
/-- A division state with numerator three and denominator two. -/
@[expose]
def inexactDivision : Config :=
  { (Config.init.write Code.Reg.denominator 2).write Code.Reg.leafSum 3 with
    pc := Code.Leaf.divideNumerator Code.leafAt }

open Listing.Machine in
/-- The division of three by two returns in three instructions, and on the positive
semidefinite Gram `[1]` the certified pivot plan enters the pivot search, halts, and
writes each sign realization once. -/
theorem example_listing_realizable_plan :
    (∃ c', ListingSteps (fun _ => 0) inexactDivision 3 c' ∧
      c'.pc = Code.Leaf.returnToSearch Code.leafAt ∧
      c'.records = inexactDivision.records ∧ c'.current = inexactDivision.current) ∧
    (∃ P : Plan 1, P.Certified 1 (1 : ZMat 1 1) ∧
      let I := inputArray 1 .sign none (1 : ZMat 1 1)
      ∃ k₁ k₂ k₃ c₁ c₂ c₃,
        ListingSteps I Config.init k₁ c₁ ∧ c₁.pc = Code.pivotCopyAt ∧
        planCells.Holds P c₁.mem ∧
        ListingSteps I c₁ k₂ c₂ ∧ c₂.pc = planCells.search ∧
        ListingSteps I c₂ k₃ c₃ ∧ HaltsAt listingProgram I (k₁ + k₂ + k₃) ∧
        c₃.records.Nodup ∧
        (∀ r, r ∈ c₃.records ↔
          ∃ A ∈ boundedRealizations (n := 1) .sign none (1 : ZMat 1 1),
            r = rowMajor A)) := by
  have h1 := listing_realizable_plan.1 (fun _ => 0) inexactDivision rfl (by decide) (by decide)
  have hmap : (Int.castRingHom ℝ).mapMatrix (1 : ZMat 1 1) =
      (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp
  have hpsd : ((Int.castRingHom ℝ).mapMatrix (1 : ZMat 1 1)).PosSemidef := by
    rw [hmap]
    refine ⟨Matrix.isHermitian_one, fun x => ?_⟩
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp [Finsupp.sum_fintype, mul_self_nonneg]
  have hrank : ((Int.castRingHom ℝ).mapMatrix (1 : ZMat 1 1)).rank ≤ 1 := by
    simp
  obtain ⟨P, hcert, _, _, _, _, hrun⟩ := listing_realizable_plan.2 1 1 (1 : ZMat 1 1) hpsd hrank
  obtain ⟨k₁, k₂, k₃, c₁, c₂, c₃, hs₁, hpc₁, hP₁, hs₂, hpc₂, _, _, _, hs₃, hhalt,
    hnodup, hmem, _⟩ := hrun .sign none
  exact ⟨h1, P, hcert, k₁, k₂, k₃, c₁, c₂, c₃, hs₁, hpc₁, hP₁, hs₂, hpc₂, hs₃, hhalt,
    hnodup, hmem⟩

end HadamardCount.Examples
