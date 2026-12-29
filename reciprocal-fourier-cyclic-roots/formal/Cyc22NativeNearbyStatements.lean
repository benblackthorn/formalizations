module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fintype.Sum
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Localization.AtPrime.Basic

public section

namespace RFNativeNearby

open Filter
open scoped BigOperators Topology

noncomputable section

/-- Twenty-two coordinate indices in the nearby arrangement. -/
abbrev Site := Fin 22
/-- Disjoint union of time and frequency labels of the nearby arrangement. -/
abbrev Mark := Site ⊕ Site
/-- Complex coordinate vectors of length twenty-two. -/
abbrev Vec := Site → ℂ
/-- Nonzero coordinate indices left after fixing the origin. -/
abbrev Free := {j : Site // j ≠ 0}

/-- Time projections and Fourier forms of the nearby arrangement. -/
@[expose] def form : Mark → (Vec →ₗ[ℂ] ℂ) :=
  Sum.elim (fun a => LinearMap.proj a) (fun j =>
    ∑ a : Site, (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (22 : ℕ)) ^
      (j.val * a.val)) • LinearMap.proj a)

/-- Central weights minus one on time labels and one on frequency labels. -/
@[expose] def centralWeight : Mark → ℂ := Sum.elim (fun _ => -1) (fun _ => 1)

/-- The actual selected labels form a balanced connected proper flat. -/
@[expose] def balancedConnectedProper (R : Finset Mark) : Prop :=
  let rank := fun S : Finset Mark =>
    Module.finrank ℂ (Submodule.span ℂ (Set.range (fun j : ↥S => form j.val)))
  (R.Nonempty ∧ (∀ i, i ∉ R → rank R < rank (insert i R)) ∧
    rank R < Fintype.card Site ∧
    ¬ ∃ S T : Finset Mark, S.Nonempty ∧ T.Nonempty ∧ Disjoint S T ∧ S ∪ T = R ∧
      rank R = rank S + rank T) ∧ (∑ i ∈ R, centralWeight i) = 0

/-- One simple loss at the literal labelled point, with the punctured
length measured in the original cleared-row polynomial local algebra. -/
@[expose] def pointwise (R : Finset Mark) : Prop :=
  let axis : Site → Vec := fun a b =>
    @ite ℂ (b = a) (Classical.propDecidable (b = a)) 1 0
  let chart : Site → MvPolynomial Free ℂ := fun a =>
    @dite (MvPolynomial Free ℂ) (a = 0) (Classical.propDecidable (a = 0))
      (fun _ => 1) (fun h => MvPolynomial.X ⟨a, h⟩)
  let chartForm : Mark → MvPolynomial Free ℂ := fun i =>
    ∑ a : Site, MvPolynomial.C (form i (axis a)) * chart a
  let weight : ℂ → Mark → ℂ := fun t i =>
    centralWeight i + t * (1 - if i = Sum.inl (0 : Site) then Fintype.card Mark else 0)
  let stationary : ℂ → Vec → Prop := fun t p =>
    (∀ i, form i p ≠ 0) ∧ ∀ z : Vec, (∑ i, weight t i * (form i z / form i p)) = 0
  let row : ℂ → Free → MvPolynomial Free ℂ := fun t a =>
    ∑ i : Mark, MvPolynomial.C (weight t i * form i (axis a.val)) *
      ∏ j ∈ (Finset.univ : Finset Mark).erase i, chartForm j
  let stalkLength : ℂ → (Free → ℂ) → ℕ := fun t p =>
    let m : Ideal (MvPolynomial Free ℂ) := RingHom.ker (MvPolynomial.aeval p).toRingHom
    letI : m.IsPrime := RingHom.ker_isPrime (MvPolynomial.aeval p).toRingHom
    let S := Localization.AtPrime m
    Module.finrank ℂ (S ⧸ Ideal.span
      (Set.range (fun j : Free => algebraMap (MvPolynomial Free ℂ) S (row t j))))
  ∃ (a : Site) (p : Vec), p a = 1 ∧ (∀ i, form i p = 0 ↔ i ∈ R) ∧
    ∃ (r : ℝ) (b : ℂ → Vec), 0 < r ∧ b 0 = p ∧ Tendsto b (𝓝 0) (𝓝 p) ∧
      ∀ᶠ t : ℂ in 𝓝 0, t ≠ 0 →
        b t a = 1 ∧ b t ∈ Metric.ball p r ∧ stationary t (b t) ∧
        (∀ y ∈ Metric.ball p r, y a = 1 → stationary t y → y = b t) ∧
        b t 0 ≠ 0 ∧ stalkLength t (fun j => (b t 0)⁻¹ * b t j.val) = 1

/-- The native nearby-loss comparison, separate from both cyclic lengths. -/
@[expose] def claim : Prop := ∀ R, balancedConnectedProper R → pointwise R

end
end RFNativeNearby
