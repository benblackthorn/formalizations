module

public import RFT41ProductEquivalence
public import RFAffineContinuity
public import RFDeletionSpecialization

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil

open Module Filter Topology Decone Loss Deletion Compactness Fibre Escape
open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Special

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E}
  (P : Patch L) (d : I)

/-- Patch readings with the distinguished inverse coordinate rescaled by the parameter. -/
noncomputable abbrev reading (ε : ℂ) (z : E) : P.J → ℂ :=
  rescale P d ε (P.readings z)

theorem reading_solves (hj : P.j ≠ d) {ε : ℂ} {z : E}
    (hz : critical L (weights P d ε) z) :
    reading P d ε z ∈ solutions (moving P d ε) :=
  (forward P d hj ε (scalar _ ⟨P.readings z,
    P.original_to_root _ (total P d ε) hz.1 hz.2⟩)).property

theorem image_sphere (hj : P.j ≠ d) {ε : ℂ} (he : ε ≠ 0) :
    solutions (moving P d ε) =
      reading P d ε '' unitCritical L (weights P d ε) := by
  apply Set.ext
  intro x
  constructor
  · intro hx
    obtain ⟨v, hv⟩ := (onPoints P d hj he ℂ).surjective (scalar _ ⟨x, hx⟩)
    have hz : v.val ∈ P.Zeros (weights P d ε) := v.property
    rw [P.image_unit _ (total P d ε)] at hz
    obtain ⟨z, hz, hv'⟩ := hz
    refine ⟨z, hz, ?_⟩
    rw [reading, hv']
    exact congrArg Subtype.val hv
  · rintro ⟨z, hz, rfl⟩
    exact reading_solves P d hj hz.2

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil
