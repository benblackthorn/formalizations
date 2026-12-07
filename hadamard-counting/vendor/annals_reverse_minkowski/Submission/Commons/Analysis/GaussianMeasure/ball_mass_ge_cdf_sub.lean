/- Modified for the Hadamard counting supplement. This file omits declarations
   outside the proof and verification closure. See the package's PROVENANCE.md. -/
/- Modified for Lean 4.36.0 and the Lean module system. -/
module
-- Modified for Lean 4.36.0 and its Mathlib release by Benedek Blackthorn.

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Mathlib.Order.CompletePartialOrder
public import Submission.Commons.Analysis.GaussianMeasure.gaussian_tail_upper
public import Submission.Commons.Analysis.GaussianMeasure.gaussian_tail_lower
public import Submission.Commons.Analysis.GaussianMeasure.gaussian_total_mass_one
public import Submission.Commons.Analysis.GaussianMeasure.gauss_cdf_tail_split
public import Submission.Commons.Measure.Integral.integrable_rexp_neg_mul_sq_norm

@[expose] public section

open MeasureTheory Set Filter
open scoped Real BigOperators ENNReal

namespace Commons.Analysis.GaussianMeasure

noncomputable section

private lemma exp_prod {n : ℕ} (v : Fin n → ℝ) :
    Real.exp (-Real.pi * ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖ ^ 2)
      = ∏ i, Real.exp (-Real.pi * (v i) ^ 2) := by
  rw [EuclideanSpace.real_norm_sq_eq, ← Real.exp_sum]
  congr 1
  rw [Finset.mul_sum]



private lemma integrable_gaussian_fin (n : ℕ) :
    Integrable (fun v : (Fin n → ℝ) =>
      Real.exp (-Real.pi * ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖ ^ 2)) := by
  have h := ((PiLp.volume_preserving_toLp (Fin n)).integrable_comp_emb
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding
      (g := fun y : EuclideanSpace ℝ (Fin n) => Real.exp (-Real.pi * ‖y‖ ^ 2)))
  simpa only [Function.comp_def] using h.mpr
    (Commons.Measure.Integral.integrable_rexp_neg_mul_sq_norm (V := EuclideanSpace ℝ (Fin n)) Real.pi Real.pi_pos)

private lemma setIntegral_toLp {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (s : Set (EuclideanSpace ℝ (Fin n))) :
    (∫ y in s, g y)
      = ∫ v in (fun v : Fin n → ℝ => (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))) ⁻¹' s,
          g (WithLp.toLp 2 v) :=
  ((PiLp.volume_preserving_toLp (Fin n)).setIntegral_preimage_emb
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding g s).symm

-- The closed ball and its complement have total Gaussian mass one.
private theorem gaussian_ball_split (n : ℕ) (R : ℝ) :
    (∫ y in {y : EuclideanSpace ℝ (Fin n) | ‖y‖ ≤ R}, Real.exp (-Real.pi * ‖y‖ ^ 2))
      + (∫ y in {y : EuclideanSpace ℝ (Fin n) | R < ‖y‖}, Real.exp (-Real.pi * ‖y‖ ^ 2)) = 1 := by
  have hInt :=
    Commons.Measure.Integral.integrable_rexp_neg_mul_sq_norm (V := EuclideanSpace ℝ (Fin n)) Real.pi Real.pi_pos
  have htot : (∫ y : EuclideanSpace ℝ (Fin n), Real.exp (-Real.pi * ‖y‖ ^ 2)) = 1 :=
    Commons.Analysis.GaussianMeasure.gaussian_total_mass_one (EuclideanSpace ℝ (Fin n))
  have hmeas : MeasurableSet {y : EuclideanSpace ℝ (Fin n) | ‖y‖ ≤ R} :=
    measurableSet_le measurable_norm measurable_const
  have hcompl := MeasureTheory.setIntegral_compl
    (s := {y : EuclideanSpace ℝ (Fin n) | ‖y‖ ≤ R}) hmeas hInt
  have hset : ({y : EuclideanSpace ℝ (Fin n) | ‖y‖ ≤ R})ᶜ = {y : EuclideanSpace ℝ (Fin n) | R < ‖y‖} := by
    ext y; simp [not_le]
  rw [hset] at hcompl
  rw [hcompl, htot]
  ring

-- One-dimensional and coordinate Gaussian tail identities and the volume of a box.


-- 1D: ∫_{|t|>R} exp(-πt²) = 2 ∫_{t>R} exp(-πt²)
private lemma abs_tail_eq (R : ℝ) (hR : 0 ≤ R) :
    (∫ t : ℝ, (if R < |t| then 1 else 0) * Real.exp (-Real.pi * t ^ 2))
      = 2 * (∫ x in Set.Ioi R, Real.exp (-Real.pi * x ^ 2)) := by
  have hmeas : MeasurableSet {t : ℝ | R < |t|} :=
    measurableSet_lt measurable_const measurable_abs
  have hf_int : Integrable (fun x : ℝ => Real.exp (-Real.pi * x ^ 2)) :=
    integrable_exp_neg_mul_sq Real.pi_pos
  have h1 : (∫ t : ℝ, (if R < |t| then 1 else 0) * Real.exp (-Real.pi * t ^ 2))
      = ∫ t in {t : ℝ | R < |t|}, Real.exp (-Real.pi * t ^ 2) := by
    rw [← integral_indicator hmeas]
    apply integral_congr_ae
    filter_upwards with t
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    by_cases h : R < |t| <;> simp [h]
  rw [h1]
  have hset : {t : ℝ | R < |t|} = Set.Ioi R ∪ Set.Iio (-R) := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioi, Set.mem_Iio]
    constructor
    · intro h
      by_cases ht : 0 ≤ t
      · left; rwa [abs_of_nonneg ht] at h
      · right; rw [abs_of_neg (lt_of_not_ge ht)] at h; linarith
    · rintro (h | h)
      · rw [abs_of_nonneg (le_of_lt (lt_of_le_of_lt hR h))]; exact h
      · rw [abs_of_neg (lt_of_lt_of_le h (by linarith))]; linarith
  rw [hset]
  have hdisj : Disjoint (Set.Ioi R) (Set.Iio (-R)) := by
    rw [Set.disjoint_left]
    intro t ht1 ht2
    simp only [Set.mem_Ioi] at ht1
    simp only [Set.mem_Iio] at ht2
    linarith
  rw [setIntegral_union hdisj measurableSet_Iio hf_int.integrableOn hf_int.integrableOn]
  have hneg : (∫ t in Set.Iio (-R), Real.exp (-Real.pi * t ^ 2))
      = ∫ t in Set.Ioi R, Real.exp (-Real.pi * t ^ 2) := by
    rw [← MeasureTheory.integral_Iic_eq_integral_Iio (x := -R)
      (f := fun x : ℝ => Real.exp (-Real.pi * x ^ 2))]
    rw [← integral_comp_neg_Ioi (c := R)
      (f := fun x : ℝ => Real.exp (-Real.pi * x ^ 2))]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x _
    ring
  rw [hneg]
  ring

-- Fubini: ∫_{v : R < |v i|} g = ∫_t (if R<|t| then 1 else 0) e^{-πt²}
private lemma coord_abs_tail {n : ℕ} (i : Fin n) (R : ℝ) :
    (∫ v in {v : Fin n → ℝ | R < |v i|},
        Real.exp (-Real.pi * ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖ ^ 2))
      = ∫ t : ℝ, (if R < |t| then 1 else 0) * Real.exp (-Real.pi * t ^ 2) := by
  have hmeas : MeasurableSet {v : Fin n → ℝ | R < |v i|} :=
    measurableSet_lt measurable_const (measurable_pi_apply i).abs
  have h1 : (∫ v in {v : Fin n → ℝ | R < |v i|},
        Real.exp (-Real.pi * ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖ ^ 2))
      = ∫ v : (Fin n → ℝ), (if R < |v i| then 1 else 0) *
          Real.exp (-Real.pi * ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖ ^ 2) := by
    rw [← integral_indicator hmeas]
    apply integral_congr_ae
    filter_upwards with v
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    by_cases h : R < |v i| <;> simp [h]
  rw [h1]
  have hprod : ∀ v : (Fin n → ℝ),
      (if R < |v i| then 1 else 0) * Real.exp (-Real.pi * ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖ ^ 2)
      = ∏ j : Fin n, ((if j = i then (if R < |v j| then 1 else 0) else 1) * Real.exp (-Real.pi * (v j) ^ 2)) := by
    intro v
    rw [exp_prod v, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_ite_eq' Finset.univ i (fun j => (if R < |v j| then 1 else 0))]
    simp
  simp_rw [hprod]
  rw [integral_fintype_prod_volume_eq_prod (E := fun _ : Fin n => ℝ)
      (f := fun j t => (if j = i then (if R < |t| then 1 else 0) else 1) * Real.exp (-Real.pi * t ^ 2))]
  rw [Finset.prod_eq_single i]
  · have : (∫ t : ℝ, (if i = i then (if R < |t| then 1 else 0) else 1) * Real.exp (-Real.pi * t ^ 2))
        = ∫ t : ℝ, (if R < |t| then 1 else 0) * Real.exp (-Real.pi * t ^ 2) := by
      apply integral_congr_ae; filter_upwards with t; simp
    rw [this]
  · intro j _ hji
    have : (∫ t : ℝ, (if j = i then (if R < |t| then 1 else 0) else 1) * Real.exp (-Real.pi * t ^ 2))
        = ∫ t : ℝ, Real.exp (-Real.pi * t ^ 2) := by
      apply integral_congr_ae; filter_upwards with t; simp [hji]
    rw [this, integral_gaussian]
    rw [div_self (ne_of_gt Real.pi_pos), Real.sqrt_one]
  · intro h; exact absurd (Finset.mem_univ i) h

-- volume of the box
private lemma volumeReal_box {n : ℕ} (R : ℝ) (hR : 0 ≤ R) :
    (volume : Measure (Fin n → ℝ)).real
      (Set.Icc (fun _ : Fin n => -R) (fun _ => R)) = (2 * R) ^ n := by
  have hab : (fun _ : Fin n => -R) ≤ (fun _ => R) := fun i => by
    show -R ≤ R; linarith
  rw [MeasureTheory.measureReal_def, Real.volume_Icc_pi_toReal hab]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  ring

-- The Gaussian mass outside the ball is bounded by coordinate tails and a volume term.
private theorem gaussian_ball_tail_upper_aux (n : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    (∫ y in {y : EuclideanSpace ℝ (Fin n) | R < ‖y‖}, Real.exp (-Real.pi * ‖y‖ ^ 2))
      ≤ 2 * n * (∫ x in Set.Ioi R, Real.exp (-Real.pi * x ^ 2))
        + (2 * R) ^ n * Real.exp (-Real.pi * R ^ 2) := by
  have htr := setIntegral_toLp (fun y : EuclideanSpace ℝ (Fin n) => Real.exp (-Real.pi * ‖y‖ ^ 2))
      {y : EuclideanSpace ℝ (Fin n) | R < ‖y‖}
  rw [htr]
  rw [show (fun v : Fin n → ℝ => (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))) ⁻¹'
        {y : EuclideanSpace ℝ (Fin n) | R < ‖y‖}
      = {v : Fin n → ℝ | R < ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖} from by
    ext v; exact Set.mem_preimage]
  set T : Set (Fin n → ℝ) := {v : Fin n → ℝ | R < ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖} with hT
  set Bad : Set (Fin n → ℝ) := {v : Fin n → ℝ | ∃ i, R < |v i|} with hBad
  set Box : Set (Fin n → ℝ) := Set.Icc (fun _ : Fin n => -R) (fun _ => R) with hBox
  set g : (Fin n → ℝ) → ℝ := fun v => Real.exp (-Real.pi * ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖ ^ 2) with hg
  change (∫ v in T, g v) ≤ 2 * n * (∫ x in Set.Ioi R, Real.exp (-Real.pi * x ^ 2)) + (2 * R) ^ n * Real.exp (-Real.pi * R ^ 2)
  have hgint : Integrable g := by rw [hg]; exact integrable_gaussian_fin n
  have hTmeas : MeasurableSet T := by
    rw [hT]
    exact measurableSet_lt measurable_const (by fun_prop)
  have hBad_eq : Bad = ⋃ i : Fin n, ({v : Fin n → ℝ | R < |v i|}) := by
    rw [hBad]; ext v; simp [Set.mem_iUnion]
  have hBadmeas : MeasurableSet Bad := by
    rw [hBad_eq]
    exact MeasurableSet.iUnion (fun i : Fin n => measurableSet_lt measurable_const (measurable_pi_apply i).abs)
  have hBoxmeas : MeasurableSet Box := by rw [hBox]; exact measurableSet_Icc
  have hcover : T ⊆ Bad ∪ Box := by
    intro v hv
    by_cases hb : v ∈ Bad
    · exact Or.inl hb
    · refine Or.inr ?_
      rw [hBad] at hb
      simp only [Set.mem_ofPred_eq, not_exists, not_lt] at hb
      rw [hBox, Set.mem_Icc]
      exact ⟨fun i => by linarith [neg_le_abs (v i), hb i],
             fun i => by linarith [le_abs_self (v i), hb i]⟩
  have hBadBox : Disjoint Bad Box := by
    rw [Set.disjoint_left]
    intro v hv1 hv2
    rw [hBad] at hv1
    simp only [Set.mem_ofPred_eq] at hv1
    rw [hBox, Set.mem_Icc] at hv2
    obtain ⟨i, hi⟩ := hv1
    have h1 : |v i| ≤ R := abs_le.mpr ⟨hv2.1 i, hv2.2 i⟩
    linarith
  have hdisj : Disjoint (T ∩ Bad) (T ∩ Box) := by
    rw [Set.disjoint_left]
    intro v hv1 hv2
    exact Set.disjoint_left.mp hBadBox hv1.2 hv2.2
  have hTeq : T ∩ Bad ∪ T ∩ Box = T := by
    apply Set.Subset.antisymm
    · rintro v (hv | hv) <;> exact hv.1
    · intro v hv
      rcases hcover hv with hb | hx
      · exact Or.inl ⟨hv, hb⟩
      · exact Or.inr ⟨hv, hx⟩
  have hsplit : (∫ v in T, g v) = (∫ v in T ∩ Bad, g v) + (∫ v in T ∩ Box, g v) := by
    have hun := setIntegral_union (f := g) hdisj (hTmeas.inter hBoxmeas)
      (hgint.integrableOn (s := T ∩ Bad)) (hgint.integrableOn (s := T ∩ Box))
    rw [hTeq] at hun
    exact hun
  have hBi : ∀ i : Fin n, MeasurableSet ({v : Fin n → ℝ | R < |v i|}) :=
    fun i => measurableSet_lt measurable_const (measurable_pi_apply i).abs
  have hsummand_int : ∀ i : Fin n,
      Integrable (fun v : Fin n → ℝ => ({v : Fin n → ℝ | R < |v i|}).indicator g v) :=
    fun i => hgint.indicator (hBi i)
  have hD1 : (∫ v in Bad, g v) ≤ 2 * n * (∫ x in Set.Ioi R, Real.exp (-Real.pi * x ^ 2)) := by
    have hstep1 : (∫ v in Bad, g v) ≤
        ∫ v, ∑ i : Fin n, ({v : Fin n → ℝ | R < |v i|}).indicator g v := by
      rw [← integral_indicator hBadmeas]
      refine integral_mono (hgint.indicator hBadmeas)
        (integrable_finsetSum Finset.univ (fun i _ => hsummand_int i)) (fun v => ?_)
      by_cases hv : v ∈ Bad
      · rw [Set.indicator_of_mem hv]
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hBad_eq ▸ hv)
        have h2 : ({v : Fin n → ℝ | R < |v i|}).indicator g v ≤
            ∑ j : Fin n, ({v : Fin n → ℝ | R < |v j|}).indicator g v :=
          Finset.single_le_sum (f := fun j : Fin n => ({v : Fin n → ℝ | R < |v j|}).indicator g v) (fun j _ => by
            by_cases hj : v ∈ ({v : Fin n → ℝ | R < |v j|})
            · rw [Set.indicator_of_mem hj]; exact Real.exp_nonneg _
            · rw [Set.indicator_of_notMem hj]) (Finset.mem_univ i)
        calc g v = ({v : Fin n → ℝ | R < |v i|}).indicator g v := (Set.indicator_of_mem hi g).symm
          _ ≤ _ := h2
      · rw [Set.indicator_of_notMem hv]
        exact Finset.sum_nonneg (fun j _ => by
          by_cases hj : v ∈ ({v : Fin n → ℝ | R < |v j|})
          · rw [Set.indicator_of_mem hj]; exact Real.exp_nonneg _
          · rw [Set.indicator_of_notMem hj])
    have hstep2 : (∫ v, ∑ i : Fin n, ({v : Fin n → ℝ | R < |v i|}).indicator g v)
        = ∑ i : Fin n, (∫ v in ({v : Fin n → ℝ | R < |v i|}), g v) := by
      rw [integral_finsetSum Finset.univ (fun i _ => hsummand_int i)]
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_indicator (hBi i)]
    have hcoord : ∀ i : Fin n, (∫ v in ({v : Fin n → ℝ | R < |v i|}), g v)
        = 2 * (∫ x in Set.Ioi R, Real.exp (-Real.pi * x ^ 2)) := by
      intro i
      rw [hg]
      rw [coord_abs_tail i R, abs_tail_eq R hR]
    calc (∫ v in Bad, g v)
        ≤ ∫ v, ∑ i : Fin n, ({v : Fin n → ℝ | R < |v i|}).indicator g v := hstep1
      _ = ∑ i : Fin n, (∫ v in ({v : Fin n → ℝ | R < |v i|}), g v) := hstep2
      _ = ∑ i : Fin n, 2 * (∫ x in Set.Ioi R, Real.exp (-Real.pi * x ^ 2)) := by
            apply Finset.sum_congr rfl; intro i _; exact hcoord i
      _ = 2 * n * (∫ x in Set.Ioi R, Real.exp (-Real.pi * x ^ 2)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
            ring
  have hD2 : (∫ v in T ∩ Box, g v) ≤ (2 * R) ^ n * Real.exp (-Real.pi * R ^ 2) := by
    have hpoint : ∀ v ∈ T ∩ Box, g v ≤ Real.exp (-Real.pi * R ^ 2) := by
      intro v hv
      have hvT : v ∈ T := hv.1
      rw [hT] at hvT
      simp only [Set.mem_ofPred_eq] at hvT
      rw [hg]
      apply Real.exp_le_exp.mpr
      have hnm : R < ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖ := hvT
      have hsq : R ^ 2 ≤ ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
        nlinarith [hR, hnm, norm_nonneg (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))]
      nlinarith [Real.pi_pos, hsq]
    have hBoxvol_ne : volume Box ≠ ∞ := by
      rw [hBox, Real.volume_Icc_pi]
      exact ENNReal.prod_ne_top (fun i _ => ENNReal.ofReal_ne_top)
    have hconst_int : IntegrableOn (fun _ : Fin n → ℝ => Real.exp (-Real.pi * R ^ 2)) (T ∩ Box) :=
      IntegrableOn.mono (integrableOn_const (μ := volume) (s := Box) hBoxvol_ne)
        Set.inter_subset_right (le_refl _)
    calc (∫ v in T ∩ Box, g v)
        ≤ (∫ _ in T ∩ Box, Real.exp (-Real.pi * R ^ 2)) :=
          setIntegral_mono_on (hgint.integrableOn) hconst_int (hTmeas.inter hBoxmeas) hpoint
      _ = ((volume : Measure (Fin n → ℝ)).real (T ∩ Box)) * Real.exp (-Real.pi * R ^ 2) := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ ((volume : Measure (Fin n → ℝ)).real Box) * Real.exp (-Real.pi * R ^ 2) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          exact measureReal_mono Set.inter_subset_right
      _ = (2 * R) ^ n * Real.exp (-Real.pi * R ^ 2) := by rw [volumeReal_box R hR]
  have hTB_le : (∫ v in T ∩ Bad, g v) ≤ (∫ v in Bad, g v) := by
    refine setIntegral_mono_set hgint.integrableOn ?_ ?_
    · exact Filter.Eventually.of_forall (fun v => Real.exp_nonneg _)
    · exact Filter.Eventually.of_forall (fun v hv => hv.2)
  calc (∫ v in T, g v) = (∫ v in T ∩ Bad, g v) + (∫ v in T ∩ Box, g v) := hsplit
    _ ≤ (∫ v in Bad, g v) + (∫ v in T ∩ Box, g v) := by linarith [hTB_le]
    _ ≤ 2 * n * (∫ x in Set.Ioi R, Real.exp (-Real.pi * x ^ 2)) + (2 * R) ^ n * Real.exp (-Real.pi * R ^ 2) := by
          linarith [hD1, hD2]


-- Gaussian tail bound with a polynomial prefactor.
private theorem gaussian_ball_tail_upper_poly_aux (n : ℕ) (R : ℝ) (hR : 1 ≤ R) :
    (∫ y in {y : EuclideanSpace ℝ (Fin n) | R < ‖y‖}, Real.exp (-Real.pi * ‖y‖ ^ 2))
      ≤ ((n : ℝ) / Real.pi + 2 ^ n) * R ^ n * Real.exp (-Real.pi * R ^ 2) := by
  have hR0 : 0 ≤ R := le_trans zero_le_one hR
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hD := gaussian_ball_tail_upper_aux n R hR0
  have hA := gaussian_tail_upper R hRpos
  have hstep1 : 2 * (↑n : ℝ) * (∫ x in Set.Ioi R, Real.exp (-Real.pi * x ^ 2))
      ≤ ((↑n : ℝ) / Real.pi) * R ^ n * Real.exp (-Real.pi * R ^ 2) := by
    have hinv : 1 / R ≤ R ^ n := by
      rw [div_le_iff₀ hRpos]
      calc (1 : ℝ) ≤ R ^ (n + 1) := one_le_pow₀ hR
        _ = R ^ n * R := by rw [pow_succ]
    have hnn : (0 : ℝ) ≤ (↑n : ℝ) / Real.pi * Real.exp (-Real.pi * R ^ 2) := by positivity
    calc 2 * (↑n : ℝ) * (∫ x in Set.Ioi R, Real.exp (-Real.pi * x ^ 2))
        ≤ 2 * (↑n : ℝ) * (Real.exp (-Real.pi * R ^ 2) / (2 * Real.pi * R)) := by
          apply mul_le_mul_of_nonneg_left hA; positivity
      _ = ((↑n : ℝ) / Real.pi * Real.exp (-Real.pi * R ^ 2)) * (1 / R) := by ring_nf
      _ ≤ ((↑n : ℝ) / Real.pi * Real.exp (-Real.pi * R ^ 2)) * R ^ n :=
          mul_le_mul_of_nonneg_left hinv hnn
      _ = ((↑n : ℝ) / Real.pi) * R ^ n * Real.exp (-Real.pi * R ^ 2) := by ring
  have hstep2 : (2 * R) ^ n * Real.exp (-Real.pi * R ^ 2)
      = 2 ^ n * R ^ n * Real.exp (-Real.pi * R ^ 2) := by rw [mul_pow]
  calc (∫ y in {y : EuclideanSpace ℝ (Fin n) | R < ‖y‖}, Real.exp (-Real.pi * ‖y‖ ^ 2))
      ≤ 2 * (↑n : ℝ) * (∫ x in Set.Ioi R, Real.exp (-Real.pi * x ^ 2))
              + (2 * R) ^ n * Real.exp (-Real.pi * R ^ 2) := hD
    _ ≤ ((↑n : ℝ) / Real.pi) * R ^ n * Real.exp (-Real.pi * R ^ 2)
              + 2 ^ n * R ^ n * Real.exp (-Real.pi * R ^ 2) := by
          rw [hstep2]; linarith [hstep1]
    _ = ((↑n : ℝ) / Real.pi + 2 ^ n) * R ^ n * Real.exp (-Real.pi * R ^ 2) := by ring

theorem ball_mass_ge_cdf_sub {n : ℕ} (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ R : ℝ in Filter.atTop,
      (∫ x : ℝ in {x : ℝ | x ≤ R - δ}, Real.exp (-Real.pi * x ^ 2)) ≤
        ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R, Real.exp (-Real.pi * ‖x‖ ^ 2) := by
  set C : ℝ := (n : ℝ) / Real.pi + 2 ^ n with hCdef
  have hCpos : 0 < C := by rw [hCdef]; positivity
  have hπδ : 0 < Real.pi * δ := by positivity
  have htend : Filter.Tendsto (fun R : ℝ => R ^ (n + 1) * Real.exp (-(Real.pi * δ) * R))
      Filter.atTop (nhds 0) := by
    refine (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((n : ℝ) + 1) (Real.pi * δ) hπδ).congr' ?_
    filter_upwards with R
    rw [show R ^ ((n : ℝ) + 1) = R ^ (n + 1) by
      rw [show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]]
  have hev : ∀ᶠ R : ℝ in Filter.atTop,
      C * R ^ (n + 1) * Real.exp (-(Real.pi * δ) * R) < Real.exp (-3 * Real.pi) := by
    have hlt : ∀ᶠ R : ℝ in Filter.atTop,
        C * (R ^ (n + 1) * Real.exp (-(Real.pi * δ) * R)) < Real.exp (-3 * Real.pi) :=
      (htend.const_mul C).eventually_lt_const (by rw [mul_zero]; exact Real.exp_pos _)
    filter_upwards [hlt] with R hR
    rw [← mul_assoc] at hR
    exact hR
  have hbound : ∀ᶠ R : ℝ in Filter.atTop,
      (1 + δ ≤ R) ∧
        (C * R ^ n * Real.exp (-Real.pi * R ^ 2)
          ≤ Real.exp (-3 * Real.pi) / (R - δ) * Real.exp (-Real.pi * (R - δ) ^ 2)) := by
    filter_upwards [hev, Filter.eventually_ge_atTop (1 + δ), Filter.eventually_gt_atTop (0 : ℝ)]
      with R hevR hRge hRgt
    have hRδ : δ ≤ R := by linarith
    have hR1 : 1 ≤ R := by linarith
    have hRdpos : 0 < R - δ := by linarith
    refine ⟨by linarith, ?_⟩
    rw [div_mul_eq_mul_div, le_div_iff₀ hRdpos]
    have hp1 : C * R ^ n * Real.exp (-Real.pi * R ^ 2) * (R - δ)
        ≤ C * R ^ (n + 1) * Real.exp (-Real.pi * R ^ 2) := by
      have hpoly : R ^ n * (R - δ) ≤ R ^ (n + 1) := by
        rw [pow_succ]
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg (le_of_lt hRgt) n)
        linarith
      calc C * R ^ n * Real.exp (-Real.pi * R ^ 2) * (R - δ)
          = (C * (R ^ n * (R - δ))) * Real.exp (-Real.pi * R ^ 2) := by ring
        _ ≤ (C * R ^ (n + 1)) * Real.exp (-Real.pi * R ^ 2) := by
            apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
            exact mul_le_mul_of_nonneg_left hpoly hCpos.le
    have hp2 : C * R ^ (n + 1) * Real.exp (-Real.pi * R ^ 2)
        ≤ Real.exp (-3 * Real.pi) * Real.exp (-Real.pi * (R - δ) ^ 2) := by
      have hlt : C * R ^ (n + 1) < Real.exp (-3 * Real.pi) * Real.exp (Real.pi * δ * R) := by
        have h1 : C * R ^ (n + 1) * Real.exp (-(Real.pi * δ) * R) * Real.exp (Real.pi * δ * R)
            = C * R ^ (n + 1) := by
          rw [mul_assoc, ← Real.exp_add,
            show -(Real.pi * δ) * R + Real.pi * δ * R = 0 by ring, Real.exp_zero, mul_one]
        calc C * R ^ (n + 1)
            = C * R ^ (n + 1) * Real.exp (-(Real.pi * δ) * R) * Real.exp (Real.pi * δ * R) := h1.symm
          _ < Real.exp (-3 * Real.pi) * Real.exp (Real.pi * δ * R) :=
              mul_lt_mul_of_pos_right hevR (Real.exp_pos _)
      calc C * R ^ (n + 1) * Real.exp (-Real.pi * R ^ 2)
          ≤ Real.exp (-3 * Real.pi) * Real.exp (Real.pi * δ * R) * Real.exp (-Real.pi * R ^ 2) :=
            mul_le_mul_of_nonneg_right hlt.le (Real.exp_pos _).le
        _ = Real.exp (-3 * Real.pi) * (Real.exp (Real.pi * δ * R) * Real.exp (-Real.pi * R ^ 2)) := by
              ring
        _ = Real.exp (-3 * Real.pi) * Real.exp (Real.pi * δ * R + -Real.pi * R ^ 2) := by rw [Real.exp_add]
        _ ≤ Real.exp (-3 * Real.pi) * Real.exp (-Real.pi * (R - δ) ^ 2) := by
            apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
            apply Real.exp_le_exp.mpr
            nlinarith [hRδ, hδ, Real.pi_pos]
    linarith [hp1, hp2]
  filter_upwards [hbound] with R hR
  obtain ⟨hRge, hb⟩ := hR
  have hRpos : 0 < R := by linarith
  have hR1 : 1 ≤ R := by linarith
  have hRd1 : 1 ≤ R - δ := by linarith
  have hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R
      = {y : EuclideanSpace ℝ (Fin n) | ‖y‖ ≤ R} := by
    ext y
    simp [Metric.mem_closedBall, dist_eq_norm_sub, sub_zero]
  rw [hball]
  have hL : (∫ x : ℝ in {x : ℝ | x ≤ R - δ}, Real.exp (-Real.pi * x ^ 2))
      = 1 - ∫ x in Set.Ioi (R - δ), Real.exp (-Real.pi * x ^ 2) := by
    have hsplit := gauss_cdf_tail_split (R - δ)
    have hio : (∫ x in Set.Iic (R - δ), Real.exp (-Real.pi * x ^ 2))
        = ∫ x in Set.Iio (R - δ), Real.exp (-Real.pi * x ^ 2) :=
      MeasureTheory.integral_Iic_eq_integral_Iio
        (x := R - δ) (f := fun x : ℝ => Real.exp (-Real.pi * x ^ 2))
    have hthis : (∫ x : ℝ in {x : ℝ | x ≤ R - δ}, Real.exp (-Real.pi * x ^ 2))
        = ∫ x in Set.Iio (R - δ), Real.exp (-Real.pi * x ^ 2) := by
      rw [← hio]; rfl
    rw [hthis]; linarith
  have hRb : (∫ y in {y : EuclideanSpace ℝ (Fin n) | ‖y‖ ≤ R}, Real.exp (-Real.pi * ‖y‖ ^ 2))
      = 1 - ∫ y in {y : EuclideanSpace ℝ (Fin n) | R < ‖y‖}, Real.exp (-Real.pi * ‖y‖ ^ 2) := by
    have hsplit := gaussian_ball_split n R
    linarith
  rw [hL, hRb]
  have hTn : (∫ y in {y : EuclideanSpace ℝ (Fin n) | R < ‖y‖}, Real.exp (-Real.pi * ‖y‖ ^ 2))
      ≤ C * R ^ n * Real.exp (-Real.pi * R ^ 2) := by
    have hthis := gaussian_ball_tail_upper_poly_aux n R hR1
    rwa [← hCdef] at hthis
  have hT1 : Real.exp (-3 * Real.pi) / (R - δ) * Real.exp (-Real.pi * (R - δ) ^ 2)
      ≤ ∫ x in Set.Ioi (R - δ), Real.exp (-Real.pi * x ^ 2) :=
    gaussian_tail_lower (R - δ) hRd1
  linarith

end

end Commons.Analysis.GaussianMeasure
