module

public import Cyc22L198Forms

public section

/- Standard charts of the weighted reciprocal graph in
   projective 21-space times projective 43-space. -/
namespace RF.CyclicRootRoles.At22
open scoped BigOperators Classical
noncomputable section

/- none is the perturbation parameter, some none the common product.
   The remaining variables are the two projective vectors. -/
/-- Variable index for a deformation parameter, a radial variable and the chart coordinates. -/
abbrev MovingSlot := Option (Option Slot)
/-- Polynomial ring of the moving graph with deformation and radial variables. -/
abbrev Ambient := MvPolynomial MovingSlot ℂ

/-- Parameter variable of the weight deformation. -/
@[expose] def epsVar : Ambient := MvPolynomial.X none
/-- Radial scale variable of the moving graph. -/
@[expose] def gVar : Ambient := MvPolynomial.X (some none)
/-- Position coordinate lifted to the moving graph ring. -/
@[expose] def position (i : G) : Ambient := MvPolynomial.X (some (some (.inl i)))
/-- Reciprocal coordinate lifted to the moving graph ring. -/
@[expose] def reciprocal (m : Mark) : Ambient := MvPolynomial.X (some (some (.inr m)))

/-- Marked linear form expressed in the moving position coordinates. -/
@[expose] def movingForm (m : Mark) : Ambient :=
  ∑ i : G, MvPolynomial.C (coefficient m i) * position i

/-- Deformed weight as a polynomial in the parameter variable. -/
@[expose] def movingWeight (h : Weight) (m : Mark) : Ambient :=
  MvPolynomial.C (central m) + epsVar * MvPolynomial.C (h m)

/-- Graph ideal with normalized position and reciprocal, product equations and dependence. -/
@[expose] def graphIdeal (h : Weight) (i : G) (m : Mark) : Ideal Ambient :=
  Ideal.span {p : Ambient |
    p = position i - 1 ∨ p = reciprocal m - 1 ∨
    (∃ j : Mark, p = movingForm j * reciprocal j - gVar * movingWeight h j) ∨
    (∃ a : G, p = ∑ j : Mark, MvPolynomial.C (coefficient j a) * reciprocal j)}

/- Contract from the open epsVar * gVar ≠ 0 before taking the
   special fibre. Neither reduction nor a radical occurs. -/
/-- Saturation of the graph ideal by the product of the parameter and radial scale. -/
@[expose] def graphClosure (h : Weight) (i : G) (m : Mark) : Ideal Ambient :=
  Ideal.span {p : Ambient |
    ∃ n : ℕ, (epsVar * gVar) ^ n * p ∈ graphIdeal h i m}

/-- Special fibre ideal obtained by setting the parameter to zero in the graph closure. -/
@[expose] def special (h : Weight) (i : G) (m : Mark) : Ideal Ambient :=
  graphClosure h i m ⊔ Ideal.span ({epsVar} : Set Ambient)

/-- Position vector and coefficient word at a candidate boundary point. -/
abbrev Pair := Vec × Weight

/-- Evaluation at the boundary pair with both auxiliary variables zero. -/
@[expose] def evaluateAt (z : Pair) : MovingSlot → ℂ
  | none => 0
  | some none => 0
  | some (some (.inl i)) => z.1 i
  | some (some (.inr m)) => z.2 m

/-- Normalized pair annihilating the equations of the special fibre. -/
@[expose] def atBoundary (h : Weight) (i : G) (m : Mark) (z : Pair) : Prop :=
  z.1 i = 1 ∧ z.2 m = 1 ∧
    ∀ p ∈ special h i m, MvPolynomial.eval (evaluateAt z) p = 0

/- Localization of the special fibre at z, not of its intersection
   with gVar=0. A fraction has exactly one scalar value there. -/
/-- Unique scalar representation of every local fraction at the boundary point. -/
@[expose] def localUnitLength (h : Weight) (i : G) (m : Mark) (z : Pair) : Prop :=
  ∀ f y : Ambient, MvPolynomial.eval (evaluateAt z) y ≠ 0 →
    ∃! a : ℂ, ∃ s : Ambient, MvPolynomial.eval (evaluateAt z) s ≠ 0 ∧
      s * (f - MvPolynomial.C a * y) ∈ special h i m

/-- Exact agreement of a mask with the position zeros and coefficient support. -/
@[expose] def reads (z : Pair) (r : Mask) : Prop := zerosAt r z.1 ∧ supportAt r z.2

/-- Unique boundary representatives and labels with local length one in each chart. -/
@[expose] def labelledSpecial (h : Weight) : Prop :=
  (∀ r ∈ labels, ∀ i : G, i ∉ r.1 → ∀ m : Mark, selected r m →
    ∃! z : Pair, atBoundary h i m z ∧ reads z r) ∧
  (∀ (i : G) (m : Mark) (z : Pair), atBoundary h i m z →
    (∃! r : Mask, r ∈ labels ∧ reads z r) ∧ localUnitLength h i m z)

end
end RF.CyclicRootRoles.At22
