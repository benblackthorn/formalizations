module

public import Cyc22L198Graph

public section

/- The boundary identity after Theorem 5.1 for complex weights. -/
namespace RF.CyclicRootRoles.At22

/-- Existence of a nonzero parameter at which the pencil meets the principal open set. -/
@[expose] def pencilMeets (P : MvPolynomial Mark ℂ) (h : Weight) : Prop :=
  ∃ e : ℂ, e ≠ 0 ∧ MvPolynomial.eval (perturb h e) P ≠ 0

/-- Generic degree, labelled boundary count and resulting length balance for the central fibre. -/
@[expose] def degreeAndLoss (gross count : ℕ) : Prop :=
  (∃ (P : MvPolynomial Mark ℂ) (h : Weight),
    degreeOpen P gross ∧ charged h ∧ pencilMeets P h ∧ labelledSpecial h) ∧
  labels.card = count ∧
  Module.Finite ℂ (Fibre central) ∧
  Module.finrank ℂ (Fibre central) + labels.card = gross

/-- Degree 495308262856 and boundary loss 3968800 in the order twenty-two chart. -/
@[expose] def printedBoundary : Prop := degreeAndLoss 495308262856 3968800

end RF.CyclicRootRoles.At22
