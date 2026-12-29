module

public import RFFibreReceiver
public import RFCompactSeparation

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Loss

open Module Filter Topology LocalChart Compactness Escape Decone Fibre
open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel
open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Special

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E} {w : I → ℂ}
  (P : Patch L) (a : Plan L w)

/-- One label for each full support; there is no equivalence relation
on flats in this index. -/
abbrev Boundary (L : I → Dual ℂ E) (w : I → ℂ) := {R : Finset I // Active L w R}

/-- Indices for the original patch zeros and the active boundary flats. -/
abbrev Tag (w : I → ℂ) := P.Zeros w ⊕ Boundary L w

/-- Boundary chart entry supplied for one active flat. -/
abbrev atFlat (r : Boundary L w) : Entry L w r.val := a r.val r.property

/-- Centres of the regions for interior solutions and incident boundary vectors. -/
noncomputable abbrev centres : Tag P w → E :=
  Sum.elim (fun p => P.representative p.val) (fun r => (atFlat a r).P.u)

/-- Local length at an interior point and unit contribution at a boundary flat. -/
noncomputable abbrev cost (w : I → ℂ) : Tag P w → ℕ :=
  Sum.elim (fun p => FreeBasis.pointLength (P.equations w) p.val) (fun _ => 1)

theorem centre_ne (t : Tag P w) : centres P a t ≠ 0 := by
  rcases t with p | r
  · exact P.rep_ne p.val
  · exact (atFlat a r).P.u_ne

theorem boundary_incident (r : Boundary L w) (i : I) :
    L i (atFlat a r).P.u = 0 ↔ i ∈ r.val :=
  entry_incident L (atFlat a r) i

theorem boundary_pole (r : Boundary L w) : ¬ Ordinary L (atFlat a r).P.u := by
  obtain ⟨i, hi⟩ := r.property.1
  exact fun ho => ho i ((boundary_incident a r i).mpr hi)

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Loss
