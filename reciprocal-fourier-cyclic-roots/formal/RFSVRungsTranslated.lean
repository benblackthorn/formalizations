module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Basic

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Koszul

open Polynomial

variable {A ι : Type*} [CommRing A]

/-- Variable translated to vanish at the chosen point. -/
noncomputable abbrev translated (p : ι → A) (i : ι) : MvPolynomial ι A :=
  MvPolynomial.X i - MvPolynomial.C (p i)

variable [DecidableEq ι]

/-- Over the possibly nonreduced quotient replace just xᵢ−pᵢ by a free variable. -/
noncomputable def freeSlot (p : ι → A) (i : ι) (I : Ideal (MvPolynomial ι A)) :
    MvPolynomial ι A →+* Polynomial (MvPolynomial ι A ⧸ I) :=
  MvPolynomial.eval₂Hom (C.comp ((Ideal.Quotient.mk I).comp MvPolynomial.C))
    (fun j => if j = i then X + C (Ideal.Quotient.mk I (MvPolynomial.C (p i)))
      else C (Ideal.Quotient.mk I (MvPolynomial.X j)))

theorem slot_scalar (p : ι → A) (i : ι) (I : Ideal (MvPolynomial ι A)) (a : A) :
    freeSlot p i I (MvPolynomial.C a) = C (Ideal.Quotient.mk I (MvPolynomial.C a)) := by
  simp only [freeSlot, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]

theorem slot_self (p : ι → A) (i : ι) (I : Ideal (MvPolynomial ι A)) :
    freeSlot p i I (translated p i) = X := by
  simp [translated, map_sub, freeSlot]

theorem slot_other (p : ι → A) (i j : ι) (I : Ideal (MvPolynomial ι A)) (hji : j ≠ i) :
    freeSlot p i I (translated p j) = C (Ideal.Quotient.mk I (translated p j)) := by
  simp [translated, freeSlot, hji, map_sub]

/-- Substituting the old translated coordinate recovers exactly the quotient map. -/
theorem slot_retract (p : ι → A) (i : ι) (I : Ideal (MvPolynomial ι A)) :
    (evalRingHom (Ideal.Quotient.mk I (translated p i))).comp (freeSlot p i I) =
      Ideal.Quotient.mk I := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [slot_scalar]
  · intro j
    by_cases hji : j = i
    · subst j
      simp [freeSlot, translated, map_sub]
    · simp [freeSlot, hji]

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Koszul
