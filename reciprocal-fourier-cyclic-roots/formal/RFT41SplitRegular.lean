module

public import RFT41SplitParameter
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Finiteness.Basic

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil

open Module Decone Loss Compactness Fibre ProductRow

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E}
  (P : Patch L) (d : I)

/-- Equivalence of the common algebra with its reindexed presentation. -/
noncomputable abbrev moveCommon :
    Uncut P d ≃ₐ[ℂ] MvPolynomial (Rest P d) (Polynomial ℂ) ⧸ idealOver P d :=
  Ideal.quotientEquivAlg (commonIdeal P d) (idealOver P d) (moveSlot P d) (maps_common P d)

theorem move_parameter :
    moveCommon P d (yslot P d) =
      Ideal.Quotient.mk (idealOver P d) (MvPolynomial.C Polynomial.X) := by
  change moveCommon P d (Ideal.Quotient.mk (commonIdeal P d) (MvPolynomial.X (slot P d))) = _
  rw [moveCommon, Ideal.quotientEquivAlg_mk, move_new]

/-- Reindexed presentation of the erasure algebra at parameter zero. -/
noncomputable abbrev moveSection :
    CoordRing (eraseRows P d) ≃ₐ[ℂ]
      MvPolynomial (Rest P d) (Polynomial ℂ) ⧸
        (idealOver P d ⊔ Ideal.span {MvPolynomial.C Polynomial.X}) := by
  refine Ideal.quotientEquivAlg (relations (eraseRows P d)) _ (moveSlot P d) ?_
  rw [eraseRows, split_rows, Ideal.map_sup, ← maps_common, Ideal.map_span, Set.image_singleton]
  change _ = idealOver P d ⊔ Ideal.span {moveSlot P d (MvPolynomial.X (slot P d))}
  rw [move_new]

/-- The marked product has not been imposed. A finite deletion section
gives regularity in the common-row quotient, with no condition on the
support of the restriction section. -/
theorem y_regular (hy : Module.Finite ℂ (CoordRing (eraseRows P d))) :
    ∀ b : Uncut P d, yslot P d * b = 0 → b = 0 := by
  let : Module.Finite ℂ (CoordRing (eraseRows P d)) := hy
  let : Module.Finite ℂ (MvPolynomial (Rest P d) (Polynomial ℂ) ⧸
      (idealOver P d ⊔ Ideal.span {MvPolynomial.C Polynomial.X})) :=
    Module.Finite.equiv (moveSection P d).toLinearEquiv
  have hr := MonicLadder.variable_regular (reindexed P d)
  intro b hb
  apply (moveCommon P d).injective
  rw [map_zero]
  apply hr
  have h := congrArg (moveCommon P d) hb
  rw [map_mul, move_parameter, map_zero] at h
  exact h

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil
