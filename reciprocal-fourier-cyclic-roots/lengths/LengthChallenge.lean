module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Cyclic roots at lengths 14 and 22

Theorem 5.1 of *Finite reciprocal Fourier fibres and the cyclic 14- and
22-root schemes*. The lengths of the two finite schemes count multiplicity.
The final divisibility statement instead concerns distinct complex points.
-/

public section


namespace CyclicLengths
open scoped BigOperators Classical

/-- Ideal of the product-one and cyclic interval-sum relations at order fourteen. -/
@[expose] noncomputable def relations14 : Ideal (MvPolynomial (ZMod 14) ℂ) :=
  Ideal.span {f : MvPolynomial (ZMod 14) ℂ |
    f = (∏ i : ZMod 14, MvPolynomial.X i) - 1 ∨
    ∃ h : ℕ, 1 ≤ h ∧ h ≤ 13 ∧
      f = ∑ i : ZMod 14, ∏ a ∈ Finset.range h, MvPolynomial.X (i + (a : ZMod 14))}

/-- Ideal of the product-one and cyclic interval-sum relations at order twenty-two. -/
@[expose] noncomputable def relations22 : Ideal (MvPolynomial (ZMod 22) ℂ) :=
  Ideal.span {f : MvPolynomial (ZMod 22) ℂ |
    f = (∏ i : ZMod 22, MvPolynomial.X i) - 1 ∨
    ∃ h : ℕ, 1 ≤ h ∧ h ≤ 21 ∧
      f = ∑ i : ZMod 22, ∏ a ∈ Finset.range h, MvPolynomial.X (i + (a : ZMod 22))}

/-- Complex coordinate ring of the cyclic fourteen-root scheme. -/
abbrev Ring14 := MvPolynomial (ZMod 14) ℂ ⧸ relations14

/-- Complex coordinate ring of the cyclic twenty-two-root scheme. -/
abbrev Ring22 := MvPolynomial (ZMod 22) ℂ ⧸ relations22

/-- Finite-dimensionality and specified complex dimension of the cyclic fourteen-root ring. -/
abbrev Length14 (a : ℕ) : Prop :=
  Module.Finite ℂ Ring14 ∧ Module.finrank ℂ Ring14 = a

/-- Finite-dimensionality and specified complex dimension of the cyclic twenty-two-root ring. -/
abbrev Length22 (b : ℕ) : Prop :=
  Module.Finite ℂ Ring22 ∧ Module.finrank ℂ Ring22 = b
end CyclicLengths


namespace CyclicLengths.At22
open scoped BigOperators Classical
noncomputable section

/-- Cyclic index group of order twenty-two. -/
abbrev G := ZMod 22

/-- Tagged indices distinguishing coordinates from Fourier forms. -/
abbrev Mark := G ⊕ G

/-- Complex weights on the coordinate and Fourier marks. -/
abbrev Weight := Mark → ℂ

/-- Complex twenty-second root with argument two pi divided by twenty-two. -/
@[expose] def zeta : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 22)

/-- Coefficient of the chosen coordinate or Fourier form at one position. -/
@[expose] def coefficient (m : Mark) (i : G) : ℂ :=
  match m with
  | .inl a => if a = i then 1 else 0
  | .inr j => zeta ^ (j.val * i.val)

/-- Zero total weight over all forty-four marks. -/
@[expose] def balanced (w : Weight) : Prop := (∑ m : Mark, w m) = 0

/-- Variable labels for the position coordinates and reciprocals of marked forms. -/
abbrev Slot := G ⊕ Mark

/-- Complex polynomial ring for the normalized critical chart. -/
abbrev Chart := MvPolynomial Slot ℂ

/-- Position variable at a cyclic index in the critical chart. -/
@[expose] def xVar (i : G) : Chart := MvPolynomial.X (.inl i)

/-- Auxiliary inverse variable for a marked linear form. -/
@[expose] def inverseVar (m : Mark) : Chart := MvPolynomial.X (.inr m)

/-- Polynomial expression of a marked form in the chart coordinates. -/
@[expose] def chartForm (m : Mark) : Chart :=
  ∑ i : G, MvPolynomial.C (coefficient m i) * xVar i

/-- Weighted logarithmic derivative expressed using the inverse variables. -/
@[expose] def logarithmic (w : Weight) (i : G) : Chart :=
  ∑ m : Mark, MvPolynomial.C (w m * coefficient m i) * inverseVar m

/-- Ideal imposing normalization, reciprocal equations and the off-origin derivative equations. -/
@[expose] def criticalIdeal (w : Weight) : Ideal Chart :=
  Ideal.span {p : Chart |
    p = xVar 0 - 1 ∨
    (∃ m : Mark, p = chartForm m * inverseVar m - 1) ∨
    (∃ i : G, i ≠ 0 ∧ p = logarithmic w i)}

/-- Coordinate algebra of the normalized critical fibre at a chosen weight. -/
abbrev Fibre (w : Weight) := Chart ⧸ criticalIdeal w

/-- Finiteness and prescribed vector-space dimension of the critical fibre. -/
@[expose] def fibreLength (w : Weight) (n : ℕ) : Prop :=
  Module.Finite ℂ (Fibre w) ∧ Module.finrank ℂ (Fibre w) = n

/-- Constant fibre length on a nonempty principal open set of balanced weights. -/
@[expose] def degreeOpen (P : MvPolynomial Mark ℂ) (n : ℕ) : Prop :=
  (∃ w : Weight, balanced w ∧ MvPolynomial.eval w P ≠ 0) ∧
  ∀ w : Weight, balanced w → MvPolynomial.eval w P ≠ 0 → fibreLength w n
end
end CyclicLengths.At22

namespace CyclicLengths.Nearby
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

/-- Every proper balanced connected flat has the stated local contribution. -/
@[expose] def claim : Prop := ∀ R, balancedConnectedProper R → pointwise R
end
end CyclicLengths.Nearby

namespace CyclicLengths.T51
open scoped Classical
noncomputable section

/-- The generic degree holds on a nonempty principal open set of balanced weights. -/
@[expose] def GenericDegree : Prop :=
  ∃ P : MvPolynomial At22.Mark ℂ, At22.degreeOpen P 495308262856

/-- The labelled flats in the local contribution formula. -/
@[expose] def BoundaryRoster : Finset (Finset CyclicLengths.Nearby.Mark) :=
  Finset.univ.filter CyclicLengths.Nearby.balancedConnectedProper

/-- Both scheme lengths, the generic degree and the contributions on the original labels. -/
@[expose] def PrintedFull : Prop :=
  Length14 8464344 ∧ Length22 495304294056 ∧ GenericDegree ∧
    BoundaryRoster.card = 3968800 ∧ CyclicLengths.Nearby.claim
end
end CyclicLengths.T51

namespace CyclicLengths.T51

/-- The whole set of solutions of the product and interval equations at order fourteen. -/
@[expose] def ListsAll (s : Finset (ZMod 14 → ℂ)) : Prop :=
  ∀ u, u ∈ s ↔
    (∏ a : ZMod 14, u a) = 1 ∧
    ∀ h : ℕ, 1 ≤ h → h ≤ 13 →
      (∑ i : ZMod 14, ∏ a ∈ Finset.range h, u (i + (a : ZMod 14))) = 0

/-- Divisibility for distinct solutions, independently of scheme length. -/
@[expose] def DistinctAt14 : Prop :=
  ∀ s : Finset (ZMod 14 → ℂ), ListsAll s →
    14 ∣ s.card ∧ s.card ≠ 8464307 ∧ 8464307 % 14 = 5
end CyclicLengths.T51


namespace CyclicLengths.T51

/-- Scheme lengths and generic balanced degree. At 22 add −43t to the
weight at coordinate zero and t to every other weight. For small nonzero t
each counted flat gives one nearby critical point of local length one in the
specified chart, tending to the indicated limit. -/
theorem schemeLengths : PrintedFull :=
  by sorry

/-- Any complete list of distinct points at length 14 has size divisible by 14. -/
theorem distinctCount : DistinctAt14 :=
  by sorry

end CyclicLengths.T51
