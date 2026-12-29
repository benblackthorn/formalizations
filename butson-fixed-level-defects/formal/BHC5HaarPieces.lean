module

public import BHC5SignedDecay
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import Mathlib.MeasureTheory.Integral.IntegrableOn

public section

/-! Actual Bochner integrals for the printed sheet argument. The caller
identifies the closed lift L, its left-invariant probability μ, and the
projection measure ν. No independent product measure is assumed. -/

noncomputable section
open MeasureTheory
open scoped Classical
namespace Butson.SheetMeasure

/-- Integral of a scalar function against the given measure. -/
def average {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℂ) : ℂ :=
  ∫ x, f x ∂μ

theorem average_eq_integral {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℂ) : average μ f = ∫ x, f x ∂μ := by rfl

private theorem average_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → ℂ} {b : ℝ} (hf : ∀ x, ‖f x‖ ≤ b) :
    ‖average μ f‖ ≤ b := by
  simpa only [average, probReal_univ, mul_one] using
    (norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := b)
      (Filter.Eventually.of_forall hf))

variable {D P : Type*} [Group D] [Group P] [MeasurableSpace D] [MeasurableSpace P]

/-- Forget the finite Fourier coordinate of a point in the lifted group. -/
@[expose] def project (L : Subgroup (D × P)) (x : L) : D := x.1.1

/-- Measurability of the sheets and the projection law for the two measures. -/
structure Sheets (L : Subgroup (D × P)) (μ : Measure L) (ν : Measure D) : Prop where
  /-- The first-coordinate projection is measurable. -/
  proj : Measurable (project L)
  /-- Projecting the lifted measure gives the specified measure on the base. -/
  image : Measure.map (project L) μ = ν
  /-- Each subset with a fixed second coordinate is measurable. -/
  slice : ∀ t : P, MeasurableSet {x : L | x.1.2 = t}
  /-- The sheet over the identity defines a measurable subset of the base. -/
  identity : MeasurableSet {g : D | (g, (1 : P)) ∈ L}

variable {L : Subgroup (D × P)} {μ : Measure L} {ν : Measure D}

theorem Sheets.projected_probability (s : Sheets L μ ν) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure ν := by
  rw [← s.image]
  exact (Measure.isProbabilityMeasure_map_iff s.proj.aemeasurable).mpr
    (inferInstance : IsProbabilityMeasure μ)

theorem Sheets.integral_project (s : Sheets L μ ν) {z : D → ℂ} (hz : Integrable z ν) :
    average ν z = average μ (fun x => z x.1.1) := by
  rw [← s.image] at hz ⊢
  exact integral_map s.proj.aemeasurable hz.aestronglyMeasurable

theorem Sheets.part_int (s : Sheets L μ ν) {z : D → ℂ} (hz : Integrable z ν) (t : P) :
    Integrable (part L z t) μ := by
  rw [← s.image] at hz
  have identify : part L z t = ({x : L | x.1.2 = t}).indicator (z ∘ project L) := by
    funext x
    by_cases h : x.1.2 = t <;> simp [Set.indicator, part, project, h]
  rw [identify]
  exact (hz.comp_measurable s.proj).indicator (s.slice t)

theorem Sheets.cut_int (s : Sheets L μ ν) {z : D → ℂ} (hz : Integrable z ν) :
    Integrable (cut L z) ν := by
  have identify : cut L z = ({g : D | (g, (1 : P)) ∈ L}).indicator z := by
    funext g
    by_cases h : (g, (1 : P)) ∈ L <;> simp [Set.indicator, cut, h]
  rw [identify]
  exact hz.indicator s.identity

variable [Fintype P]

theorem Sheets.paired_int (s : Sheets L μ ν) {a : D → ℂ} (τ : P → ℂ) (r : ℕ)
    (hs : Integrable (seedPower a r) ν) : Integrable (paired L a τ r) μ := by
  have expand : paired L a τ r =
      (fun x : L => ∑ t : P, part L (seedPower a r) t x * τ t ^ r) := by
    funext x
    rw [Finset.sum_eq_single_of_mem x.1.2 (Finset.mem_univ _)]
    · unfold paired part seedPower
      rw [ite_eq_left rfl, mul_pow]
    · intro t _ ht
      unfold part
      rw [ite_eq_right (Ne.symm ht), zero_mul]
  rw [expand]
  exact integrable_finsetSum Finset.univ
    (f := fun t : P => fun x : L => part L (seedPower a r) t x * τ t ^ r)
    (fun t _ => (s.part_int hs t).mul_const _)

variable [MeasurableMul L] [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ]

theorem Sheets.laws (s : Sheets L μ ν) {f : D → ℂ} (hf : Integrable f ν) :
    Laws L f (average μ) (average ν) := by
  let : IsProbabilityMeasure ν := s.projected_probability
  have valid (z : D → ℂ) (hz : z = f ∨ z = (fun _ => 1)) : Integrable z ν := by
    rcases hz with rfl | rfl
    · exact hf
    · exact integrable_const (1 : ℂ)
  constructor
  · unfold average
    rw [integral_const, probReal_univ, one_smul]
  · intro a t z _
    exact integral_mul_left_eq_self (μ := μ) (part L z t) a
  · intro z hz
    exact s.integral_project (s.cut_int (valid z hz))
  · intro z hz
    exact integral_finsetSum Finset.univ (f := fun t : vertical L => part L z t.1)
      (fun t _ => s.part_int (valid z hz) t.1)
  · exact integral_finsetSum Finset.univ (f := fun t : P => part L (fun _ => 1) t)
      (fun t _ => s.part_int (integrable_const (1 : ℂ)) t)

/-- Only the seed powers need to be integrable at entry. The projection
identity transfers the complement bound without assuming all of D is hit. -/
theorem Sheets.pieces (s : Sheets L μ ν) {a : D → ℂ} (τ : P → ℂ)
    (seed : ∀ r, Integrable (seedPower a r) ν) :
    Pieces L a τ (average μ) (average ν) := by
  constructor
  · intro r
    exact s.laws (seed r)
  · intro r
    exact integral_sub (s.paired_int τ r (seed r)) (s.part_int (seed r) 1)
  · intro r
    exact integral_sub (seed r) (s.cut_int (seed r))
  · intro r b _ h
    exact average_bound h
  · intro r b _ h
    have hi : Integrable (away L a r) ν := (seed r).sub' (s.cut_int (seed r))
    rw [s.integral_project hi]
    exact average_bound h

end Butson.SheetMeasure
end
