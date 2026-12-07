/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.LatticePoints.TranslateBall
public import HadamardCount.LatticePoints.Gaussian.CharacterTaylor
import Mathlib.Analysis.Real.Pi.Bounds
import HadamardCount.LatticePoints.CharacterApproximation
import HadamardCount.LatticePoints.BinomialRate
import HadamardCount.LatticePoints.Gaussian.GramCovolume
import HadamardCount.LatticePoints.BinomialAnalytic

/-!
# The bounds of Proposition 2.3 from a measure on the dual lattice

`HasUniformSubgaussianMeasure K` asks for a probability measure whose image modulo `K` is
invariant under translation and which is subgaussian with proxy `e/(2π)`. The proof of
Proposition 2.3 obtains such a measure for the dual lattice from Theorem 1.1 of Letwin,
Reis and Rothvoss. Given it, this file proves the first assertion of Proposition 2.3 for
a weakly stable lattice: a closed ball of radius `r` contains at most `2 binom(k + d, d)`
points of a translate, where `d = ⌈4πe r²⌉`. By scaling it proves (2.1) for a `D`-weakly
stable lattice. Both hold for a lattice of full rank in `E`, and for a lattice of rank `k`
in a subspace `V` with the translate and the centre anywhere in `E`.
-/

public section

noncomputable section

open MeasureTheory Module
open scoped InnerProductSpace

namespace HadamardCount.LatticePoints

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- There is a probability measure on `E` whose image modulo `K` is invariant under
translation and which is subgaussian with proxy `e/(2π)` in every direction. -/
@[expose]
def HasUniformSubgaussianMeasure [MeasurableSpace E] (K : AddSubgroup E) : Prop :=
  ∃ μ : Measure E, IsProbabilityMeasure μ ∧
    (Measure.map ((↑) : E → E ⧸ K) μ).IsAddLeftInvariant ∧
    SubgaussianMeasure μ (Real.exp 1 / (2*Real.pi))

variable [FiniteDimensional ℝ E]

section FullRank

variable [MeasurableSpace E] [BorelSpace E]

/-- The count in the proof of Proposition 2.3 for `r ≥ 1/2`. Given a measure as in
`HasUniformSubgaussianMeasure K`, distinct frequencies of norm at most `r` whose differences
are integral on `K` number at most `2 binom(dim E + d, d)`, where `d = ⌈4πe r²⌉`. -/
theorem binomial_of_uniform_subgaussian_measure
    {ι : Type*} [Fintype ι]
    (K : AddSubgroup E) (μ : Measure E) [IsProbabilityMeasure μ]
    (hunif : (Measure.map ((↑) : E → E ⧸ K) μ).IsAddLeftInvariant)
    (hmgf : SubgaussianMeasure μ (Real.exp 1 / (2*Real.pi)))
    (r : ℝ) (hrsmall : 1/2 ≤ r) (ξ : ι → E)
    (hξ : Function.Injective ξ)
    (hint : ∀ i j, IntegralOnSubgroup K (ξ j - ξ i))
    (hr : ∀ i, ‖ξ i‖ ≤ r) :
    let d := ballCountDegree r
    Fintype.card ι ≤ 2 * (finrank ℝ E+d).choose d := by
  let c := Real.exp 1 / (2*Real.pi)
  let v := 2*Real.pi*Real.exp 1*r^2
  let d := ballCountDegree r
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hv : v = c*(2*Real.pi*r)^2 := by
    dsimp only [v,c]
    field_simp [Real.pi_pos.ne']
  have hvmin : 2 ≤ v := by
    have hπ : (3:ℝ) ≤ Real.pi := Real.pi_gt_three.le
    have he : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
    have hp : (3:ℝ)*2 ≤ Real.pi*Real.exp 1 := mul_le_mul hπ he (by norm_num) Real.pi_pos.le
    have hr2 : 1/4 ≤ r^2 := by nlinarith [sq_nonneg (r-1/2)]
    calc
      (2:ℝ) ≤ (2*(3*2))*(1/4) := by norm_num
      _ ≤ (2*(Real.pi*Real.exp 1))*r^2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hp (by norm_num)) hr2 (by norm_num) (by positivity)
      _ = v := by dsimp only [v]; ring
  have hd : 2*v ≤ (d:ℝ) := by
    change 2*v ≤ (⌈4*Real.pi*Real.exp 1*r^2⌉₊:ℝ)
    rw [show 2*v = 4*Real.pi*Real.exp 1*r^2 by dsimp only [v]; ring]
    exact Nat.le_ceil _
  refine binomial_of_scalar_character_approximation K μ hunif c r v hc hv hmgf
    ξ hξ hint hr d ?_
  intro T hT hstats
  refine ⟨truncatedHermite v (d+1), ?_, ?_⟩
  · have hdg := truncatedHermite_natDegree_le v (d+1)
    omega
  · exact (mgf_character_approximation_mean_square μ T hT v (by linarith) hstats
      (d + 1) 2 (by norm_num)).2.trans (character_approximation_half v d hvmin hd)

/-- The first assertion of Proposition 2.3 for a weakly stable lattice `L` of full rank
in `E`, given a measure as in `HasUniformSubgaussianMeasure` for its dual lattice: a closed
ball of radius `r` contains at most `2 binom(dim E + d, d)` points of the translate
`t + L`, where `d = ⌈4πe r²⌉`. -/
theorem translateBall_card_le_binomial_of_measure {k : ℕ}
    (b : Basis (Fin k) ℝ E)
    (H : WeaklyStableGram 1 (Submodule.span ℤ (Set.range b)))
    (hlift : HasUniformSubgaussianMeasure (basisLattice (reciprocalBasis b)))
    (t c : E) (r : ℝ) :
    let d := ballCountDegree r
    (translateBall (Submodule.span ℤ (Set.range b)) t c r).ncard ≤
      2 * (finrank ℝ E+d).choose d := by
  classical
  let L := Submodule.span ℤ (Set.range b)
  let S := translateBall L t c r
  let d := ballCountDegree r
  change S.ncard ≤ 2 * (finrank ℝ E+d).choose d
  by_cases hs : r < 1/2
  · have hsmall : S.ncard ≤ 1 := weaklyStable_translateBall_small H hs
    have hchoose := Nat.choose_pos (show d ≤ finrank ℝ E+d by omega)
    omega
  obtain ⟨μ, hprob, hunif, hmgf⟩ := hlift
  have : IsProbabilityMeasure μ := hprob
  let : Fintype S := (translateBall_finite L t c r).fintype
  let ξ := fun z : S => (z:E)-c
  have hinj : Function.Injective ξ := fun x y h => Subtype.ext (sub_left_injective h)
  have hint (i j : S) : IntegralOnSubgroup (basisLattice (reciprocalBasis b)) (ξ j-ξ i) := by
    apply (integralOn_reciprocal_iff b _).mpr
    obtain ⟨x,hx,he⟩ := i.property.1
    obtain ⟨y,hy,hf⟩ := j.property.1
    have hsub : ξ j-ξ i = y-x := by
      change ((j:E)-c)-((i:E)-c) = _
      rw [←he,←hf]
      change ((t+y)-c)-((t+x)-c) = y-x
      abel
    exact hsub ▸ L.sub_mem hy hx
  have hn (z : S) : ‖ξ z‖ ≤ r := by
    change ‖(z:E)-c‖ ≤ r
    rw [←dist_eq_norm]
    exact z.property.2
  have hb := binomial_of_uniform_subgaussian_measure _ μ hunif hmgf r
    (not_lt.mp hs) ξ hinj hint hn
  simpa only [Set.ncard_eq_toFinset_card',Set.toFinset_card] using hb

/-- The bound (2.1) for a `D`-weakly stable lattice `L` of full rank in `E`, with weak
stability in its covolume form, given a measure as in `HasUniformSubgaussianMeasure` for
the dual of `D⁻¹L`. -/
theorem translateBall_log_le_of_measure {k : ℕ} (b : Basis (Fin k) ℝ E)
    (t c : E) (A N D h R : ℝ) (hN : 0 ≤ N) (hD : 1 ≤ D) (hh : 1 ≤ h)
    (H : CovolumeLowerBound (Submodule.span ℤ (Set.range b)) D)
    (hn : (finrank ℝ E:ℝ) ≤ h*N) (hR : R ≤ A*Real.sqrt N)
    (hlift : HasUniformSubgaussianMeasure (basisLattice (reciprocalBasis
      (b.map (inverseDilate (lt_of_lt_of_le zero_lt_one hD)))))) :
    Real.log (max 1 ((translateBall (Submodule.span ℤ (Set.range b)) t c R).ncard : ℝ)) ≤
      ballCountConstant A * (N / D^2) * Real.log (3*h*D^2) := by
  let hD0 : 0 < D := lt_of_lt_of_le zero_lt_one hD
  let f := inverseDilate (E := E) hD0
  let B := b.map f
  let L := Submodule.span ℤ (Set.range B)
  let S := translateBall (Submodule.span ℤ (Set.range b)) t c R
  let r := A*Real.sqrt N/D
  let T := translateBall L (f t) (f c) r
  have H' := inverseDilate_weaklyStable b hD0
    ((weaklyStableGram_iff_covolumeLowerBound _ _).mpr ⟨hD0, H⟩)
  have hle : S.ncard ≤ T.ncard := by
    apply (translateBall_ncard_dilate_le b hD0 t c R).trans
    apply Set.ncard_le_ncard _ (translateBall_finite L _ _ _)
    intro y hy
    exact ⟨hy.1,hy.2.trans (div_le_div_of_nonneg_right hR hD0.le)⟩
  refine log_card_ball_le_of_binomial (finrank ℝ E) S.ncard A N D h hN hD hh hn ?_ ?_
  · intro hs
    exact hle.trans (weaklyStable_translateBall_small H' hs)
  · exact hle.trans (translateBall_card_le_binomial_of_measure B H' hlift _ _ r)

end FullRank

/-- The first assertion of Proposition 2.3 for a weakly stable lattice `L` of rank `k`
in a subspace `V`, with the translate and the centre anywhere in `E`, given a measure as
in `HasUniformSubgaussianMeasure` for its dual lattice in `V`. -/
theorem ambientTranslateBall_card_le_binomial_of_measure {k : ℕ}
    (V : Submodule ℝ E) [MeasurableSpace V] [BorelSpace V]
    (b : Basis (Fin k) ℝ V)
    (H : WeaklyStableGram 1 (Submodule.span ℤ (Set.range b)))
    (hlift : HasUniformSubgaussianMeasure (basisLattice (reciprocalBasis b)))
    (t c : E) (r : ℝ) :
    let d := ballCountDegree r
    (ambientTranslateBall V (Submodule.span ℤ (Set.range b)) t c r).ncard ≤
      2 * (k+d).choose d := by
  have heq : finrank ℝ V = k := by
    simpa only [Fintype.card_fin] using finrank_eq_card_basis b
  have hproj := (ambientTranslateBall_projection V (Submodule.span ℤ (Set.range b)) t c r).2
  have hcount := translateBall_card_le_binomial_of_measure b H hlift
    0 (V.orthogonalProjectionOnto (c-t)) r
  simpa only [heq] using hproj.trans hcount

/-- The bound (2.1) for a `D`-weakly stable lattice `L` of rank `k` in a subspace `V`,
with the translate and the centre anywhere in `E`, given a measure as in
`HasUniformSubgaussianMeasure` for the dual of `D⁻¹L` in `V`. -/
theorem ambientTranslateBall_log_le_of_measure {k : ℕ}
    (V : Submodule ℝ E) [MeasurableSpace V] [BorelSpace V]
    (b : Basis (Fin k) ℝ V) (t c : E)
    (A N D h R : ℝ) (hN : 0 ≤ N) (hD : 1 ≤ D) (hh : 1 ≤ h)
    (H : CovolumeLowerBound (Submodule.span ℤ (Set.range b)) D)
    (hn : (k:ℝ) ≤ h*N) (hR : R ≤ A*Real.sqrt N)
    (hlift : HasUniformSubgaussianMeasure (basisLattice (reciprocalBasis
      (b.map (inverseDilate (lt_of_lt_of_le zero_lt_one hD)))))) :
    Real.log (max 1
      ((ambientTranslateBall V (Submodule.span ℤ (Set.range b)) t c R).ncard : ℝ)) ≤
      ballCountConstant A * (N / D^2) * Real.log (3*h*D^2) := by
  have heq : finrank ℝ V = k := by
    simpa only [Fintype.card_fin] using finrank_eq_card_basis b
  have hproj := (ambientTranslateBall_projection V (Submodule.span ℤ (Set.range b)) t c R).2
  have hcast :
      ((ambientTranslateBall V (Submodule.span ℤ (Set.range b)) t c R).ncard:ℝ) ≤
        ((translateBall (Submodule.span ℤ (Set.range b)) 0
          (V.orthogonalProjectionOnto (c-t)) R).ncard:ℝ) := by exact_mod_cast hproj
  have hmono := Real.log_le_log (by positivity) (max_le_max_left (1:ℝ) hcast)
  exact hmono.trans (translateBall_log_le_of_measure b
    0 (V.orthogonalProjectionOnto (c-t)) A N D h R hN hD hh H (heq.symm ▸ hn) hR hlift)

end HadamardCount.LatticePoints
