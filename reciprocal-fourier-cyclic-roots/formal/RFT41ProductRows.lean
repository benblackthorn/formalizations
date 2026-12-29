module

public import RFDeletionPulse
public import RFAffinePolynomial
public import RFSVSpecialCoefficients
import Mathlib.Algebra.MvPolynomial.Eval

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil

open Module Decone Loss Deletion Compactness Fibre
open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Special

variable {I E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E} (P : Patch L) (d : I)
  {S : Type*} [CommRing S] [Algebra ℂ S]

/-- Weights on the line joining the deletion base and its pulse direction. -/
noncomputable abbrev weights (ε : ℂ) := pencil (base d P.j) (pulse d P.j) ε

omit [FiniteDimensional ℂ E] in
theorem total (ε : ℂ) : ∑ i, weights P d ε i = 0 := by
  rw [weights, pencil_sum, base_total, pulse_total, mul_zero, add_zero]

omit [FiniteDimensional ℂ E] in
theorem new_weight (hj : P.j ≠ d) (ε : ℂ) : weights P d ε d = ε := by
  rw [weights, pencil, base_new hj]
  simp [pulse, Ne.symm hj]

omit [FiniteDimensional ℂ E] in
theorem other_weight {i : I} (hi : i ≠ d) (hj : i ≠ P.j) (ε : ℂ) :
    weights P d ε i = direction P.j i := by
  simp [weights, pencil, base, pulse, hi, hj]

/-- Keep every original slot. Only the added reciprocal changes its
meaning: the new coordinate is ε times the original inverse. -/
noncomputable abbrev centre (q : P.J) : MvPolynomial P.J ℂ :=
  P.equations (direction P.j) q + if q = Sum.inr d then 1 else 0

/-- Variation equal to minus one at the omitted row and zero elsewhere. -/
noncomputable abbrev increment (q : P.J) : MvPolynomial P.J ℂ :=
  if q = Sum.inr d then -1 else 0

/-- Central product equations perturbed in the indicated direction. -/
noncomputable abbrev moving (ε : ℂ) :=
  fixedRows (centre P d) (increment P d) ε

theorem marked_eval (ε : ℂ) (v : P.J → S) :
    MvPolynomial.aeval v (moving P d ε (.inr d)) =
      P.atCoords (P.x v) (L d) * P.invs v d - algebraMap ℂ S ε := by
  simp only [moving, fixedRows, centre, increment, ite_true]
  rw [map_add, map_add, P.polynomial_eval]
  simpa only [map_mul, MvPolynomial.aeval_C, Patch.system, Sum.elim_inr, map_one,
    map_neg, mul_neg, mul_one, sub_add_cancel] using
    (sub_eq_add_neg (P.atCoords (P.x v) (L d) * P.invs v d) (algebraMap ℂ S ε)).symm

theorem common_eval (ε : ℂ) (v : P.J → S) {q : P.J} (hq : q ≠ .inr d) :
    MvPolynomial.aeval v (moving P d ε q) = P.system (direction P.j) v q := by
  simp only [moving, fixedRows, centre, increment, ite_eq_right hq, mul_zero, add_zero,
    P.polynomial_eval]

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil
