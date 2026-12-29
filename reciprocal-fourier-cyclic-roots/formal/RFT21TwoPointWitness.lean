module

import Mathlib.Algebra.Field.ZMod
public import RFT21FaceStatement
import RFT21FullFace
import RFT21NativeFaceConformance
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! The two-point group tests the prime case, a negative value and its endpoint. -/

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed
open scoped Classical
open BoundaryFibre

/-- All clauses at order two, without an outside hypothesis. -/
theorem two_point_profile : claim (ZMod 2) :=
  Endpoint.full_face (ZMod 2)

/-- With two sites the group is cyclic of prime order. The principal weight
is positive at the ideal profile and vanishes at the negative endpoint. -/
theorem two_point_clauses :
    (Module.finrank ℂ (idealScheme (ZMod 2)) : ℤ) = 2 ∧
    finiteFibre (fun (χ : AddChar (ZMod 2) ℂ) g => χ g)
      (fun χ g => χ (-g)) (negativePowers (ZMod 2) 1) 0 ∧
    finiteFibre (fun (χ : AddChar (ZMod 2) ℂ) g => χ g)
      (fun χ g => χ (-g)) (negativePowers (ZMod 2) 2) 0 := by
  obtain ⟨_, _, length, prime, negative⟩ := Native.full_face_conforms (ZMod 2)
  have card : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  refine ⟨?_, negative 1 (by norm_num [card]), negative 2 (by norm_num [card])⟩
  rw [(length (by rw [card]; decide)).2.1, prime inferInstance (by rw [card]; decide), card]
  decide

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed
