module

import RFT21DeletionGraphOfMap
public import RFT21DeletionCoordsCarrier
public import RFT21DeletionArrays
public import RFT21DeletionSlotsInterface

public section

/- Universal coordinates at the actual two quotients. The first ideal
   has the literal BoundaryFibre equations and the second the bilinear
   coordinate rows; no radical has been taken on either side. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Readback
open Pencil BoundaryFibre
open scoped Classical

variable (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Ideal of the original reciprocal equations with the ideal power profile. -/
abbrev original : Ideal (MvPolynomial (G ⊕ G) ℂ) :=
  Ideal.span (Set.range (equations (forward G) (backward G) (idealPowers G) 0))

/-- Ideal of the enlarged graph with central weights. -/
abbrev full : Ideal (Deletion.Raw (Label G) ℂ) :=
  Deletion.relations (space G) (origin G) (central G)

/-- Full labelled graph algebra at central weights. -/
abbrev Whole := Deletion.Coords (space G) (origin G) (central G)

/-- Class of a time variable in the original quotient. -/
@[expose] def X (g : G) : idealScheme G := slot (original G) (.inl g)
/-- Class of a reciprocal time variable in the original quotient. -/
@[expose] def Z (g : G) : idealScheme G := slot (original G) (.inr g)
/-- Primal labelled variable of the enlarged quotient. -/
@[expose] def U (i : Label G) : Whole G := slot (full G) (.inl i)
/-- Dual labelled variable of the enlarged quotient. -/
@[expose] def D (i : Label G) : Whole G := slot (full G) (.inr i)

omit [DecidableEq G] in
theorem original_rows : GraphRows G (stamp G) (X G) (Z G) := by
  apply (graph_iff G _ _).mp
  intro i
  unfold raw
  have vars : Sum.elim (X G) (Z G) = slot (original G) := by
    funext j
    cases j <;> rfl
  rw [vars,slot_eval]
  change Ideal.Quotient.mk (original G)
    (equations (forward G) (backward G) (idealPowers G) 0 i) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i,rfl⟩)

omit [DecidableEq G] in
theorem full_rows : Deletion.Graph (space G) (origin G) (central G) (U G) (D G) := by
  refine Deletion.graph_of_map (V:=space G) (o:=origin G) (w:=central G)
    (Ideal.Quotient.mkₐ ℂ (full G)) ?_
  intro i
  change Ideal.Quotient.mk (full G)
    (Deletion.equation (space G) (origin G) (central G) i) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i,rfl⟩)

end Readback
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
