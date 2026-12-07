/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.PartialHadamard.Extension.MajorBounds
import HadamardCount.PartialHadamard.Extension.InnerSigns

/-!
# Step 3 of the proof of Lemma 4.2: the inner region

Each point of the inner region has a nonempty set `S` of columns with `|c_j · θ| ≥ π/4`.
For each such support of size at most `L`, the integrand is compared with the weight of
`μ_S`, whose normalizing integral is at most `e^(2ks/n)` times `Z_∅`, and with the
probability under `μ_S` that every phase in `S` is large. Summing over the supports gives
`innerRegion_explicit_bound`.
-/

public section

namespace HadamardCount.PartialHadamard

open MeasureTheory
open scoped ENNReal

/-- The columns `j` with `|c_j · θ| ≥ π/4`. -/
@[expose]
noncomputable def badColumns {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℤ)
    (θ : Fin k → ℝ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun j => Real.pi/4≤|columnPhase A θ j|)

/-- The sets `S` of columns with `1 ≤ |S| ≤ L`. -/
@[expose]
noncomputable def innerSupports (n L : ℕ) : Finset (Finset (Fin n)) := by
  classical
  exact Finset.univ.filter (fun S => 1≤S.card ∧ S.card≤L)

/-- The points `θ` with `|c_j · θ| ≥ π/4` for every `j ∈ S`. -/
@[expose]
def largePhasesUnweighted {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℤ) (S : Finset (Fin n)) :
    Set (Fin k → ℝ) :=
  {θ | ∀ j ∈ S, Real.pi/4≤|columnPhase A θ j|}

private theorem largePhasesUnweighted_measurable {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℤ) (S : Finset (Fin n)) :
    MeasurableSet (largePhasesUnweighted A S) := by
  have he : largePhasesUnweighted A S = ⋂ j : S,
      {θ : Fin k → ℝ | Real.pi/4≤|columnPhase A θ j.val|} := by
    ext θ
    simp [largePhasesUnweighted]
  rw [he]
  exact MeasurableSet.iInter fun j =>
    (isClosed_le continuous_const (by unfold columnPhase; fun_prop)).measurableSet

private theorem inner_support_sum {n L : ℕ} (f : ℕ → ℝ) :
    (∑ S ∈ innerSupports n L, f S.card) =
      ∑ s ∈ Finset.Icc 1 L, (n.choose s : ℝ)*f s := by
  classical
  have hMaps : Set.MapsTo Finset.card
      (innerSupports n L : Set (Finset (Fin n)))
      (Finset.Icc 1 L : Set ℕ) := by
    intro S hS
    simpa [innerSupports] using hS
  rw [← Finset.sum_fiberwise_of_maps_to hMaps (fun S => f S.card)]
  apply Finset.sum_congr rfl
  intro s hs
  have hF : (innerSupports n L).filter (fun S => S.card=s) =
      (Finset.univ : Finset (Fin n)).powersetCard s := by
    ext S
    simp only [innerSupports, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨⟨h.symm ▸ (Finset.mem_Icc.mp hs).1, h.symm ▸ (Finset.mem_Icc.mp hs).2⟩, h⟩
  rw [hF]
  have hK :
      (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s, f S.card) =
      ∑ _ ∈ (Finset.univ : Finset (Fin n)).powersetCard s, f s := by
    apply Finset.sum_congr rfl
    intro S hS
    rw [(Finset.mem_powersetCard.mp hS).2]
  rw [hK]
  simp [Finset.card_powersetCard, nsmul_eq_mul]

/-- Let `A` be a sign matrix of positive width `n`, and let `B(s) > 0` for `1 ≤ s ≤ L`.
Suppose that at each point `θ` of the ball `rkBall k n`, at most `L` columns have
`|c_j · θ| ≥ π/4`. For every set `S` of columns with `1 ≤ |S| ≤ L`, assume that
`∑_{j∉S} (c_j · θ)² ≥ (n/2) ‖θ‖²` and `∑_{j∈S} (c_j · θ)² ≤ B(|S|) ‖θ‖²`
for every `θ`.

The absolute value of the integral of the real part over the inner region
`rkBall k n \ majorRegion A` is at most
`e^(‖v‖²) Z_∅ ∑_{s=1}^L binom(n, s) 2^s exp(2ks/n - n (π/4)² s / (4 B(s)))`. -/
theorem innerRegion_explicit_bound {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℤ) (v : Fin n → ℝ) (hn : 0<n)
    (hsign : IsSignMatrix k n A)
    (L : ℕ) (B : ℕ → ℝ) (hB : ∀ s, 1≤s → s≤L → 0<B s)
    (hCap : ∀ θ ∈ rkBall k n, (badColumns A θ).card≤L)
    (hGram : ∀ S ∈ innerSupports n L, ∀ x,
      (n:ℝ)/2*‖x‖^2≤retainedSquares A S x)
    (hRestrict : ∀ S ∈ innerSupports n L, ∀ x : ExtensionSpace k,
      (∑ j ∈ S, (phaseLinear A j x)^2)≤B S.card*‖x‖^2) :
    |regionIntegral A v (rkBall k n \ majorRegion A)| ≤
      Real.exp (squaredNorm v)*convexExtensionPartition A ∅ *
        ∑ s ∈ Finset.Icc 1 L, (n.choose s:ℝ)*(2:ℝ)^s*
          Real.exp (2*(k:ℝ)*(s:ℝ)/(n:ℝ) -
            ((n:ℝ)*(Real.pi/4)^2*(s:ℝ))/(4*B s)) := by
  classical
  let U := innerSupports n L
  let D := rkBall k n \ majorRegion A
  let f (θ : Fin k → ℝ) := (tiltIntegrand A v θ).re
  let a := Real.pi/4
  let α := (n:ℝ)/2
  let W (S : Finset (Fin n)) :=
    (largePhasesUnweighted A S).indicator (convexExtensionProductWeight A S)
  let z := convexExtensionPartition A ∅
  let c := Real.exp (squaredNorm v)
  have hα : 0<α := by positivity
  have hn' : (0:ℝ)<(n:ℝ) := by exact_mod_cast hn
  have hD : MeasurableSet D :=
    (rkBall_measurable k n).diff (majorRegion_measurable A)
  have hF : Continuous f := by
    change Continuous (fun θ => (tiltIntegrand A v θ).re)
    unfold tiltIntegrand columnPhase
    fun_prop
  have hWi (S : Finset (Fin n)) (hS : S∈U) : Integrable (W S) :=
    (unweightedConvexExtensionWeight_integrable A S α hα (hGram S hS)).indicator
      (largePhasesUnweighted_measurable A S)
  have hW0 (S : Finset (Fin n)) (x : Fin k → ℝ) : 0≤W S x :=
    Set.indicator_nonneg (fun _ _ => Real.exp_nonneg _) _
  have hG : Integrable (fun x => c*∑ S ∈ U, W S x) :=
    (integrable_finsetSum U (fun S hS => hWi S hS)).const_mul c
  have hDom : ∀ᵐ x ∂volume.restrict D, ‖f x‖ ≤ c*∑ S ∈ U, W S x := by
    filter_upwards [ae_restrict_mem hD] with x hx
    let S := badColumns A x
    have hS : S∈U := by
      have hnot : ¬∀ j, |columnPhase A x j|<Real.pi/4 :=
        fun hh => hx.2 ⟨hx.1, hh⟩
      push Not at hnot
      obtain ⟨j, hj⟩ := hnot
      have hnS : S.Nonempty := ⟨j, by simp [S, badColumns, hj]⟩
      simpa [U, innerSupports] using And.intro (Finset.card_pos.mpr hnS) (hCap x hx.1)
    have hSmall (j : Fin n) (hj : j∉S) : |columnPhase A x j|≤Real.pi/4 :=
      (lt_of_not_ge (by simpa [S, badColumns] using hj)).le
    have hLarge : x∈largePhasesUnweighted A S := by
      intro j hj
      simpa [S, badColumns] using hj
    have hNorm := (Complex.abs_re_le_norm (tiltIntegrand A v x)).trans
      (tilt_norm_le_convexExtensionProduct A S v x hSmall)
    rw [Real.norm_eq_abs]
    refine hNorm.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _))
    rw [← Set.indicator_of_mem hLarge (convexExtensionProductWeight A S)]
    exact Finset.single_le_sum (fun T _ => hW0 T x) hS
  have hf : IntegrableOn f D := hG.integrableOn.mono' hF.aestronglyMeasurable hDom
  have hUpper : |regionIntegral A v D| ≤ c*(∑ S ∈ U, ∫ x, W S x) := by
    unfold regionIntegral
    rw [← Real.norm_eq_abs]
    calc
      _ ≤ ∫ x in D, ‖f x‖ := norm_integral_le_integral_norm f
      _ ≤ ∫ x in D, c*∑ S ∈ U, W S x := integral_mono_ae hf.norm hG.integrableOn hDom
      _ ≤ ∫ x, c*∑ S ∈ U, W S x :=
        integral_mono_measure Measure.restrict_le_self (ae_of_all _ (fun x =>
          mul_nonneg (Real.exp_nonneg _) (Finset.sum_nonneg (fun S _ => hW0 S x)))) hG
      _ = _ := by rw [integral_const_mul, integral_finsetSum U hWi]
  apply hUpper.trans
  have hOne (S : Finset (Fin n)) (hS : S∈U) :
      (∫ x, W S x) ≤ z*((2:ℝ)^S.card * Real.exp ((k:ℝ)/α*(S.card:ℝ) -
        α*a^2*(S.card:ℝ)/(2*B S.card))) := by
    have hSSize : 1≤S.card ∧ S.card≤L := by simpa [U, innerSupports] using hS
    have hN : S.Nonempty := Finset.card_pos.mp hSSize.1
    have hZ := convexExtensionPartition_pos A S α hα (hGram S hS)
    have hM := convexExtensionMeasure_real_preimage A S (largePhasesUnweighted A S)
      (largePhasesUnweighted_measurable A S) α hα (hGram S hS)
    have hTail := largeColumnPhases_tail A S hN a α (B S.card) (by positivity) hα
      (hB S.card hSSize.1 hSSize.2) (hGram S hS) (hRestrict S hS)
    change (convexExtensionMeasure A S).real
      (unweightedCoordinates k ⁻¹' largePhasesUnweighted A S) ≤ _ at hTail
    rw [hM] at hTail
    have hQ := (div_le_iff₀ hZ).1 hTail
    have hRatio := convexExtensionPartition_ratio A S α hα hsign (hGram S hS)
    unfold W
    rw [integral_indicator (largePhasesUnweighted_measurable A S)]
    refine hQ.trans ?_
    calc
      _ ≤ ((2:ℝ)^S.card * Real.exp (-α*a^2*(S.card:ℝ)/(2*B S.card)))*
          (Real.exp ((k:ℝ)/α*(S.card:ℝ))*z) := mul_le_mul_of_nonneg_left hRatio (by positivity)
      _ = z*((2:ℝ)^S.card * (Real.exp ((k:ℝ)/α*(S.card:ℝ)) *
          Real.exp (-α*a^2*(S.card:ℝ)/(2*B S.card)))) := by ring
      _ = _ := by rw [← Real.exp_add]; congr 3; ring
  have hBound := Finset.sum_le_sum (s := U) (fun S hS => hOne S hS)
  rw [← Finset.mul_sum] at hBound
  have h := mul_le_mul_of_nonneg_left hBound (Real.exp_nonneg (squaredNorm v))
  dsimp [z, c, U] at h
  let g (s : ℕ) := (2:ℝ)^s * Real.exp ((k:ℝ)/α*(s:ℝ)-α*a^2*(s:ℝ)/(2*B s))
  change c * (∑ i ∈ U, ∫ x, W i x) ≤
    c * (z * ∑ i ∈ innerSupports n L, g i.card) at h
  rw [inner_support_sum (n := n) (L := L) g] at h
  have he :
      (∑ s ∈ Finset.Icc 1 L, (n.choose s:ℝ)*g s) =
        ∑ s ∈ Finset.Icc 1 L, (n.choose s:ℝ)*(2:ℝ)^s *
          Real.exp (2*(k:ℝ)*(s:ℝ)/(n:ℝ)-((n:ℝ)*(Real.pi/4)^2*(s:ℝ))/(4*B s)) := by
    apply Finset.sum_congr rfl
    intro s hs
    have hA : (k:ℝ)/α*(s:ℝ)-α*a^2*(s:ℝ)/(2*B s) =
        2*(k:ℝ)*(s:ℝ)/(n:ℝ) - ((n:ℝ)*(Real.pi/4)^2*(s:ℝ))/(4*B s) := by
      dsimp [α, a]
      ring
    dsimp [g]
    rw [hA]
    ring
  rw [he] at h
  rw [mul_assoc]
  exact h

end HadamardCount.PartialHadamard
