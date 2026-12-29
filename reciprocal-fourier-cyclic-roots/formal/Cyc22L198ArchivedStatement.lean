module

public import RFProtected_Legendre_Kary_Signed_ProjectiveDeconeData
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# Archived RF boundary and cyclic-root statement vocabulary

Exact definition span from the archived order-14/22 statement source.
This interface includes the literature-input predicates and the original
nearby-loss predicate, but no unfinished theorem declaration.
-/

public section

set_option autoImplicit false
noncomputable section
open Filter
open scoped BigOperators Topology

namespace RFPalomar.Boundary

universe u v

/-- A labelled complex projective arrangement in a chosen affine chart.
The theorem requires the chosen infinity form to be evaluation at the
chosen coordinate; every essential arrangement admits such coordinates. -/
structure Arrangement (A : Type u) (I : Type v) where
  /-- Coordinate used to normalize the boundary arrangement. -/
  coordinate : A
  /-- Distinguished index at infinity in the boundary arrangement. -/
  infinity : I
  /-- Complex linear forms of the boundary arrangement. -/
  form : I → ((A → ℂ) →ₗ[ℂ] ℂ)
  /-- Complex weight attached to each form of the boundary arrangement. -/
  weight : I → ℂ

variable {A : Type u} {I : Type v} (D : Arrangement A I)

/-- One ambient standard basis vector. -/
@[expose] def axis := @Legendre.Kary.Signed.Laurent.FourierNewton.coordinateVector

/-- Rank of the span of the forms at these labels, with labels retained. -/
@[expose] def centralRank (R : Finset I) : ℕ :=
  Module.finrank ℂ (Submodule.span ℂ (Set.range (fun j : ↥R => D.form j.val)))

/-- An index set that is nonempty, closed under span, proper, and whose
represented matroid is connected (no additive-rank partition). -/
@[expose] def ConnectedProperFlat [Fintype A] [DecidableEq I] (R : Finset I) : Prop :=
  R.Nonempty ∧ (∀ i, i ∉ R → (centralRank D) R < (centralRank D) (insert i R)) ∧
    (centralRank D) R < Fintype.card A ∧
    ¬ ∃ S T : Finset I, S.Nonempty ∧ T.Nonempty ∧ Disjoint S T ∧ S ∪ T = R ∧
      (centralRank D) R = (centralRank D) S + (centralRank D) T

/-- Free coordinates of the chart in which the chosen coordinate is one. -/
abbrev Free := {a : A // a ≠ D.coordinate}

/-- The affine-coordinate polynomial for a normalized ambient coordinate. -/
@[expose] def chartCoordinate (a : A) : MvPolynomial (Free D) ℂ := by
  classical
  exact if h : a = D.coordinate then 1 else MvPolynomial.X ⟨a,h⟩

variable [Fintype A] [Fintype I]

/-- The affine restriction of an original labelled linear form. -/
@[expose] def chartForm (i : I) : MvPolynomial (Free D) ℂ :=
  ∑ a, MvPolynomial.C (D.form i (axis a)) * (chartCoordinate D) a

/-- The product of all the affine restrictions; inverting it removes
precisely the arrangement, without changing the labels. -/
@[expose] def denominator : MvPolynomial (Free D) ℂ := ∏ i, (chartForm D) i

variable [DecidableEq I]

/-- The literal labelled balanced connected proper flats, not symmetry orbits. -/
@[expose] def balancedFlats : Finset (Finset I) := by
  classical
  exact Finset.univ.filter (fun R => (ConnectedProperFlat D) R ∧ (∑ i ∈ R, D.weight i) = 0)

/-- The ideal of the complex evaluation point of an affine polynomial chart. -/
@[expose] def polynomialPointIdeal {J : Type*} (p : J → ℂ) : Ideal (MvPolynomial J ℂ) :=
  RingHom.ker (MvPolynomial.aeval p).toRingHom

instance polynomialPointIdeal_isPrime {J : Type*} (p : J → ℂ) :
    (polynomialPointIdeal p).IsPrime := RingHom.ker_isPrime (MvPolynomial.aeval p).toRingHom

/-- The full local algebra of a polynomial zero, not its residue field. -/
abbrev PolynomialPointAlgebra {J : Type*} (F : J → MvPolynomial J ℂ) (p : J → ℂ) :=
  let S := Localization.AtPrime (polynomialPointIdeal p)
  S ⧸ Ideal.span (Set.range (fun j => algebraMap (MvPolynomial J ℂ) S (F j)))

/-- Ambient log-stationarity away from every arrangement hyperplane. -/
@[expose] def PoleFreeStationary (p : A → ℂ) : Prop :=
  (∀ i, D.form i p ≠ 0) ∧ ∀ z : A → ℂ, (∑ i, D.weight i * (D.form i z / D.form i p)) = 0

/-- The explicit total-zero generic-direction perturbation: weight
increment 1 at each ordinary label and 1 minus the label count at infinity. -/
@[expose] def perturb (ε : ℂ) : Arrangement A I :=
  { D with weight := fun i => D.weight i + ε * (1 - if i = D.infinity then Fintype.card I else 0) }

/-- Clearing the common product denominator of the actual free log rows.
At a pole-free point this multiplies the ideal generators by a unit. -/
@[expose] def clearedCriticalRow (a : (Free D)) : MvPolynomial (Free D) ℂ :=
  ∑ i, MvPolynomial.C (D.weight i * D.form i (axis a.val)) *
    ∏ j ∈ (Finset.univ : Finset I).erase i, (chartForm D) j

/-- One branch approaching the literal boundary ray; for all sufficiently
small nonzero parameters it is the unique nearby normalized stationary
point in its chart and has original unreduced local length one. -/
@[expose] def HasOneSimpleBoundaryLoss (R : Finset I) : Prop :=
  ∃ (a : A) (p : A → ℂ), p a = 1 ∧ (∀ i, D.form i p = 0 ↔ i ∈ R) ∧
    ∃ (r : ℝ) (b : ℂ → A → ℂ), 0 < r ∧ b 0 = p ∧ Tendsto b (𝓝 0) (𝓝 p) ∧
      ∀ᶠ ε : ℂ in 𝓝 0, ε ≠ 0 →
        let P := (perturb D) ε
        b ε a = 1 ∧ b ε ∈ Metric.ball p r ∧ (PoleFreeStationary P) (b ε) ∧
        (∀ y ∈ Metric.ball p r, y a = 1 → (PoleFreeStationary P) y → y = b ε) ∧
        b ε D.coordinate ≠ 0 ∧
        Module.finrank ℂ (PolynomialPointAlgebra (clearedCriticalRow P)
          (fun j => (b ε D.coordinate)⁻¹ * b ε j.val)) = 1

/-- The actual coordinate and positive Fourier forms, with weights
minus one and plus one respectively and infinity the zeroth coordinate. -/
@[expose] def cyclicArrangement (n : ℕ) [NeZero n] : Arrangement (Fin n) ((Fin n) ⊕ (Fin n)) where
  coordinate := 0
  infinity := Sum.inl 0
  form := Sum.elim (fun a => LinearMap.proj a) (fun j =>
    ∑ a : Fin n, (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / n) ^
      (j.val * a.val)) • LinearMap.proj a)
  weight := Sum.elim (fun _ => -1) (fun _ => 1)

namespace Arrangement

export RFPalomar.Boundary
  (centralRank ConnectedProperFlat Free chartCoordinate chartForm denominator
    balancedFlats PoleFreeStationary perturb clearedCriticalRow HasOneSimpleBoundaryLoss)

end Arrangement

end RFPalomar.Boundary

end
