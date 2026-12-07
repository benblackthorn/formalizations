/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Complex.Circle

/-!
# Orthonormality of characters

`character u` is the character `y ↦ e^{2πi⟨u, y⟩}`, and `IntegralOnSubgroup K u` says that
`⟨u, k⟩` is an integer for every `k` in `K`. For a probability measure whose image modulo
`K` is invariant under translation, the characters of distinct frequencies with all
differences integral on `K` are orthonormal in `L²`. In the proof of Proposition 2.3 the
frequencies differ by vectors of `Λ`, which are integral on `K = Λ^*`.
-/

public section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace HadamardCount.LatticePoints

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [MeasurableSpace E] [BorelSpace E]

/-- The character `y ↦ e^{2πi⟨u, y⟩}`. -/
@[expose]
def character (u : E) : AddChar E Circle :=
  Real.fourierChar.compAddMonoidHom (innerSL ℝ u).toLinearMap.toAddMonoidHom

omit [MeasurableSpace E] [BorelSpace E] in
lemma character_apply (u y : E) : character u y = Real.fourierChar ⟪u,y⟫_ℝ := rfl

private lemma character_measurable (u : E) :
    Measurable (fun y : E => (character u y : ℂ)) :=
  (continuous_subtype_val.comp
    (Real.continuous_fourierChar.comp (innerSL ℝ u).continuous)).measurable

/-- `⟨u, k⟩` is an integer for every `k ∈ K`. For a lattice `K` of full rank, this says
that `u` lies in the dual lattice. -/
@[expose]
def IntegralOnSubgroup (K : AddSubgroup E) (u : E) : Prop :=
  ∀ k ∈ K, ∃ n : ℤ, ⟪u,k⟫_ℝ = (n : ℝ)

omit [MeasurableSpace E] [BorelSpace E] in
private lemma character_trivial_on (K : AddSubgroup E) (u : E)
    (hu : IntegralOnSubgroup K u) : K ≤ (character u).toAddMonoidHom.ker := by
  intro k hk
  obtain ⟨n, hn⟩ := hu k hk
  change character u k = 1
  apply Circle.ext
  rw [character_apply, hn, Real.fourierChar_apply, Circle.coe_one]
  convert Complex.exp_int_mul_two_pi_mul_I n using 2
  push_cast
  ring

/-- If the image of `μ` modulo `K` is invariant under translation and `u ≠ 0` is integral
on `K`, the character of `u` has integral zero. -/
theorem integral_character_zero_of_uniform_quotient
    (K : AddSubgroup E) (μ : Measure E)
    (hunif : (Measure.map ((↑) : E → E ⧸ K) μ).IsAddLeftInvariant)
    (u : E) (hu : IntegralOnSubgroup K u) (h0 : u ≠ 0) :
    (∫ y, (character u y : ℂ) ∂μ) = 0 := by
  let ν : Measure (E ⧸ K) := Measure.map ((↑) : E → E ⧸ K) μ
  let χ : AddChar (E ⧸ K) Circle := AddChar.toAddMonoidHomEquiv.symm
    (QuotientAddGroup.lift K (character u).toAddMonoidHom (character_trivial_on K u hu))
  let f : (E ⧸ K) → ℂ := fun z => (χ z : ℂ)
  have hf (x : E) : f (x : E ⧸ K) = character u x := rfl
  have hmf : Measurable f :=
    QuotientAddGroup.measurable_from_quotient.mpr (character_measurable u)
  obtain ⟨s, hs⟩ : ∃ s : ℝ, Real.fourierChar s ≠ 1 := by
    by_contra! h
    exact Real.fourierChar_ne_one (DFunLike.ext _ _ fun s => h s)
  let y := (s / ‖u‖^2) • u
  have hpair : ⟪u,y⟫_ℝ = s := by
    rw [show y = (s / ‖u‖^2) • u from rfl, real_inner_smul_right, real_inner_self_eq_norm_sq]
    exact div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr h0))
  have hny : f (y : E ⧸ K) ≠ 1 := by
    intro he
    have he' : character u y = 1 := Circle.ext he
    exact hs (by simpa only [character_apply, hpair] using he')
  let t : (E ⧸ K) → (E ⧸ K) := fun z => (y : E ⧸ K) + z
  have hmt : Measurable t := by
    apply QuotientAddGroup.measurable_from_quotient.mpr
    exact QuotientAddGroup.measurable_coe.comp (continuous_const.add continuous_id).measurable
  have hν : Measure.map t ν = ν := hunif.map_add_left_eq_self (y : E ⧸ K)
  have ht (z : E ⧸ K) : f (t z) = f (y : E ⧸ K) * f z := by
    simp only [f, t, AddChar.map_add_eq_mul, Circle.coe_mul]
  have hz : (∫ z, f z ∂ν) = 0 := by
    apply eq_zero_of_mul_eq_self_left hny
    calc
      f (y : E ⧸ K) * (∫ z, f z ∂ν) = ∫ z, f (t z) ∂ν := by
        simp only [ht, integral_const_mul]
      _ = ∫ z, f z ∂(Measure.map t ν) :=
        (integral_map hmt.aemeasurable hmf.aestronglyMeasurable).symm
      _ = ∫ z, f z ∂ν := by rw [hν]
  exact (integral_map (μ := μ) QuotientAddGroup.measurable_coe.aemeasurable
    hmf.aestronglyMeasurable).symm.trans hz

theorem character_memLp (μ : Measure E) [IsFiniteMeasure μ] (u : E) :
    MemLp (fun y : E => (character u y : ℂ)) 2 μ :=
  MemLp.of_bound (character_measurable u).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun _ => (Circle.norm_coe _).le)

/-- The character of `u` as a class in `L²(μ)`, for a finite measure `μ`. -/
@[expose]
def characterL2 (μ : Measure E) [IsFiniteMeasure μ] (u : E) : Lp ℂ 2 μ :=
  (character_memLp μ u).toLp _

lemma characterL2_ae (μ : Measure E) [IsFiniteMeasure μ] (u : E) :
    characterL2 μ u =ᵐ[μ] (fun y : E => (character u y : ℂ)) :=
  (character_memLp μ u).coeFn_toLp

/-- Let `μ` be a probability measure whose image modulo `K` is invariant under translation.
Distinct frequencies `ξ_i` with every difference integral on `K` give orthonormal characters
in `L²(μ)`. -/
theorem orthonormal_character_of_uniform_quotient {ι : Type*}
    (K : AddSubgroup E) (μ : Measure E) [IsProbabilityMeasure μ]
    (hunif : (Measure.map ((↑) : E → E ⧸ K) μ).IsAddLeftInvariant)
    (ξ : ι → E) (hξ : Function.Injective ξ)
    (hint : ∀ i j, IntegralOnSubgroup K (ξ j - ξ i)) :
    Orthonormal ℂ (fun i => characterL2 μ (ξ i)) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  calc
    ⟪characterL2 μ (ξ i), characterL2 μ (ξ j)⟫_ℂ =
        ∫ y, (character (ξ j - ξ i) y : ℂ) ∂μ := by
      rw [MeasureTheory.L2.inner_def]
      apply integral_congr_ae
      filter_upwards [characterL2_ae μ (ξ i), characterL2_ae μ (ξ j)] with y hi hj
      rw [hi, hj, RCLike.inner_apply, ← Circle.coe_inv_eq_conj]
      simp only [character_apply, inner_sub_left, AddChar.map_sub_eq_div,
        Circle.coe_inv, div_eq_mul_inv, Circle.coe_mul]
    _ = if i = j then 1 else 0 := by
      split_ifs with he
      · subst j
        simp [character_apply]
      · exact integral_character_zero_of_uniform_quotient K μ hunif _ (hint i j)
          (sub_ne_zero.mpr fun h => he (hξ h).symm)

end HadamardCount.LatticePoints
