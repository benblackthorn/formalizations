module

import RFSVBasisConservation
public import RFAffineFinite
public import RFAffineParameter

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Decone

open Module LocalChart Compactness Escape
open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel
open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Special
open Filter Topology

namespace Patch

variable {I E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E} (P : Patch L)

omit [DecidableEq I] in
/-- About any isolated ordinary solution one and the same
neighbourhood conserves length for the actual deformed systems. -/
theorem ordinary_length (w m : I → ℂ) (p : P.Zeros w) (O : Set (P.J → ℂ))
    (ho : IsOpen O) (hp : p.val ∈ O) (hi : ∀ q ∈ O, q ∈ P.Zeros w → q = p.val) :
    ∃ U : Set (P.J → ℂ), IsOpen U ∧ p.val ∈ U ∧ U ⊆ O ∧
      ∀ᶠ ε : ℂ in 𝓝 0, ∃ Z : Finset (P.J → ℂ),
        (∀ q, q ∈ Z ↔ q ∈ U ∧ q ∈ P.Zeros (fun i => w i + ε * m i)) ∧
        (∀ q ∈ Z, Module.Finite ℂ (PointFactor (P.equations (fun i => w i + ε * m i)) q)) ∧
        (∑ q ∈ Z, FreeBasis.pointLength (P.equations (fun i => w i + ε * m i)) q) =
          FreeBasis.pointLength (P.equations w) p.val := by
  obtain ⟨U, hu, hpu, hsub, he⟩ := FreeBasis.local_conservation
    (P.equations w) (P.slope m) p.val O ho hp p.property hi
  refine ⟨U, hu, hpu, hsub, he.mono ?_⟩
  intro ε h
  rw [P.fixed] at h
  exact h

end Patch

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Decone
