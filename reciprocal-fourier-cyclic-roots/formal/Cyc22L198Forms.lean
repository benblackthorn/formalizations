module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.RootsOfUnity.Complex

public section

/- The forms for the arrangement at order 22. Left labels are coordinates, right labels Fourier
forms; there is no symmetry quotient. -/
namespace RF.CyclicRootRoles.At22
open scoped BigOperators Classical
noncomputable section

/-- Cyclic index group of order twenty-two. -/
abbrev G := ZMod 22
/-- Tagged indices distinguishing coordinates from Fourier forms. -/
abbrev Mark := G ⊕ G
/-- Complex vectors indexed by the cyclic group of order twenty-two. -/
abbrev Vec := G → ℂ
/-- Complex weights on the coordinate and Fourier marks. -/
abbrev Weight := Mark → ℂ
/-- Pair of sets selecting coordinate marks and Fourier marks. -/
abbrev Mask := Finset G × Finset G

/-- Complex twenty-second root with argument two pi divided by twenty-two. -/
@[expose] def zeta : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 22)

/-- Coefficient of the chosen coordinate or Fourier form at one position. -/
@[expose] def coefficient (m : Mark) (i : G) : ℂ :=
  match m with
  | .inl a => if a = i then 1 else 0
  | .inr j => zeta ^ (j.val * i.val)

/-- Linear combination evaluating a marked form at a vector. -/
@[expose] def form (m : Mark) (x : Vec) : ℂ := ∑ i : G, coefficient m i * x i

/-- Central weight negative on coordinates and positive on Fourier marks. -/
@[expose] def central : Weight := Sum.elim (fun _ => -1) (fun _ => 1)

/-- Zero total weight over all forty-four marks. -/
@[expose] def balanced (w : Weight) : Prop := (∑ m : Mark, w m) = 0

/-- Affine pencil through the central weights in the prescribed direction. -/
@[expose] def perturb (h : Weight) (e : ℂ) : Weight := fun m => central m + e * h m

/-- Membership of a mark in the corresponding half of a mask. -/
@[expose] def selected (r : Mask) (m : Mark) : Prop :=
  match m with
  | .inl a => a ∈ r.1
  | .inr j => j ∈ r.2

/-- Simultaneous vanishing of the selected forms. -/
@[expose] def commonZero (r : Mask) (x : Vec) : Prop :=
  ∀ m : Mark, selected r m → form m x = 0

/-- Closure of a mask under vanishing on its common zero space. -/
@[expose] def flat (r : Mask) : Prop :=
  ∀ m : Mark, (∀ x : Vec, commonZero r x → form m x = 0) → selected r m

/-- Selection of at least one mark with at least one mark omitted. -/
@[expose] def proper (r : Mask) : Prop :=
  (∃ m : Mark, selected r m) ∧ (∃ m : Mark, ¬selected r m)

/-- Balanced direction with nonzero sum on every proper flat of equal side sizes. -/
@[expose] def charged (h : Weight) : Prop :=
  balanced h ∧ ∀ r : Mask, proper r → flat r → r.1.card = r.2.card →
    (∑ m : Mark, if selected r m then h m else 0) ≠ 0

/-- The selected marks are exactly the forms vanishing at the vector. -/
@[expose] def zerosAt (r : Mask) (x : Vec) : Prop :=
  ∀ m : Mark, form m x = 0 ↔ selected r m

/-- The selected marks are exactly the nonzero entries of a coefficient word. -/
@[expose] def supportAt (r : Mask) (c : Weight) : Prop :=
  ∀ m : Mark, c m ≠ 0 ↔ selected r m

/-- Vanishing of the weighted sum of the marked linear forms. -/
@[expose] def dependence (c : Weight) : Prop :=
  ∀ i : G, (∑ m : Mark, c m * coefficient m i) = 0

/- The common kernel is a line (incident rank 21). The relation line
   has full support. Both are bilinear statements over ℂ. -/
/-- Proper equal-size mask with unique projective zero and unique supported projective relation. -/
@[expose] def circuitPoint (r : Mask) : Prop :=
  proper r ∧ r.1.card = r.2.card ∧
  (∃ x : Vec, x ≠ 0 ∧ zerosAt r x ∧
    ∀ y : Vec, commonZero r y → ∃ a : ℂ, ∀ i : G, y i = a * x i) ∧
  (∃ c : Weight, c ≠ 0 ∧ supportAt r c ∧ dependence c ∧
    ∀ d : Weight, dependence d → (∀ m : Mark, ¬selected r m → d m = 0) →
      ∃ a : ℂ, ∀ m : Mark, d m = a * c m)

/-- All masks satisfying the projective zero and dependence conditions. -/
@[expose] def labels : Finset Mask := Finset.univ.filter circuitPoint

/- Projective deconing at x₀=1. Every form is inverted separately. -/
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
end RF.CyclicRootRoles.At22
