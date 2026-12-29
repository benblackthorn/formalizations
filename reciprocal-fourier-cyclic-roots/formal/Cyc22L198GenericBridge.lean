module

import Cyc22EraseSegreDegreePriceInterface
public import Cyc22L198DegreeInterface

public section

/- No numerical, regularity or reducedness assumption. The degree of the
   literal deconed quotient is exactly the signed sum on the original
   masks. Its witness is a fixed weight, not an assumed generic point. -/
namespace RF.CyclicRootRoles.At22.CompareAtlas
open scoped BigOperators Classical
open Cyc22.LengthInterface (labelledEuler SignedLedger Critical)
open Cyc22.LengthInterface.Nonresonant (atlas)
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior.Spread.Compare
open Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint.Deletion
  (Admissible)

theorem full_quotient_bill (w : Weight) (total : balanced w)
    (outside : MvPolynomial.eval w Audit.discriminant ≠ 0) :
    Module.Finite ℂ (Fibre w) ∧
    (Module.finrank ℂ (Fibre w) : ℤ) = -labelledEuler zeta := by
  have adm : Admissible w := ⟨total, (Audit.discr_iff w).mp outside⟩
  obtain ⟨fin,price⟩ := Cyc22.LengthInterface.Nonresonant.Marks.degree_of_pairs zeta adm
  rw [original_sum zeta] at price
  obtain ⟨finite,e⟩ := transport w total (nonzero_on_open w outside)
    (Module.finrank ℂ (atlas zeta w)) fin rfl
  exact ⟨finite,(congrArg (fun n : ℕ => (n : ℤ)) e).trans price⟩

theorem open_at_anchor :
    degreeOpen Audit.discriminant (Module.finrank ℂ (Fibre Audit.anchorWeight)) ∧
    (Module.finrank ℂ (Fibre Audit.anchorWeight) : ℤ) = -labelledEuler zeta := by
  have a := full_quotient_bill Audit.anchorWeight Audit.anchor_ok.1 Audit.anchor_ok.2
  refine ⟨⟨⟨Audit.anchorWeight,Audit.anchor_ok⟩,?_⟩,a.2⟩
  intro w total outside
  obtain ⟨finite,p⟩ := full_quotient_bill w total outside
  exact ⟨finite,Nat.cast_injective (p.trans a.2.symm)⟩

theorem open_iff_signed :
    degreeOpen Audit.discriminant 495308262856 ↔ SignedLedger zeta := by
  obtain ⟨gen,price⟩ := open_at_anchor
  constructor
  · intro h
    have size := (h.2 Audit.anchorWeight Audit.anchor_ok.1 Audit.anchor_ok.2).2
    unfold SignedLedger
    rw [← price, size]; rfl
  · intro bill
    have size : Module.finrank ℂ (Fibre Audit.anchorWeight) = 495308262856 :=
      Nat.cast_injective (show (Module.finrank ℂ (Fibre Audit.anchorWeight) : ℤ) =
        ((495308262856 : ℕ) : ℤ) from price.trans bill)
    rw [size] at gen
    exact gen

end RF.CyclicRootRoles.At22.CompareAtlas
