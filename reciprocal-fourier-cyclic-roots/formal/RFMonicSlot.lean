module

public import RFSVRungsTranslated
import Mathlib.Algebra.Polynomial.Eval.Coeff

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.MonicLadder

open Polynomial
open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Koszul

variable {A ι : Type*} [CommRing A]

/-- A monic annihilator will be substituted in one slot only. -/
noncomputable abbrev plug (p : A[X]) (i : ι) : MvPolynomial ι A :=
  p.eval₂ MvPolynomial.C (MvPolynomial.X i)

variable [DecidableEq ι]

theorem slot_comp (i : ι) (I : Ideal (MvPolynomial ι A)) :
    (freeSlot 0 i I).comp MvPolynomial.C =
      C.comp ((Ideal.Quotient.mk I).comp MvPolynomial.C) :=
  RingHom.ext fun a => slot_scalar 0 i I a

theorem slot_new (i : ι) (I : Ideal (MvPolynomial ι A)) (p : A[X]) :
    freeSlot 0 i I (plug p i) = p.map ((Ideal.Quotient.mk I).comp MvPolynomial.C) := by
  have hx : freeSlot 0 i I (MvPolynomial.X i) = X := by
    simpa only [translated, Pi.zero_apply, map_zero, sub_zero] using slot_self 0 i I
  rw [plug, hom_eval₂, slot_comp, hx, ← eval₂_map, eval₂_C_X]

theorem slot_old (i j : ι) (I : Ideal (MvPolynomial ι A)) (hji : j ≠ i) (p : A[X]) :
    freeSlot 0 i I (plug p j) = C (Ideal.Quotient.mk I (plug p j)) := by
  have hx : freeSlot 0 i I (MvPolynomial.X j) = C (Ideal.Quotient.mk I (MvPolynomial.X j)) := by
    simpa only [translated, Pi.zero_apply, map_zero, sub_zero] using slot_other 0 i j I hji
  rw [plug, hom_eval₂, slot_comp, hx, ← eval₂_map, eval₂_at_apply,
    hom_eval₂, eval_map]

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.MonicLadder
