module

public import RFT21NegativeMarks
public import RFT21CapBaseInterface
public import RFT21CapTreeInterface
public import RFT21CapSpanInterface
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.Algebra.Module.Submodule.Basic
public import RFT21CapCoordinateInterface

public section

/- Original positive-character coordinates; all labelled time and frequency forms are retained. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Cap
open Module
open scoped BigOperators Classical

variable (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Positions of the coordinate and character tests. -/
abbrev Address :=
  @Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint.Label

/-- Coordinate evaluations and their character-weighted sums. -/
@[expose] def literal : Address G → Test G :=
  Sum.elim (time G) (fun χ : AddChar G ℂ => ∑ g : G, χ g • time G g)

theorem literal_law : Marginal (rowRank (literal G)) := by
  let : Module.Finite ℂ (Test G) :=
    Module.Finite.of_surjective (coordinates G).symm.toLinearMap (coordinates G).symm.surjective
  exact row_law (literal G)

theorem full : rowRank (literal G) Finset.univ = Fintype.card G := by
  have top : block (literal G) Finset.univ = ⊤ := by
    apply top_unique
    intro f _
    rw [← reconstruction G f]
    apply (block (literal G) Finset.univ).sum_mem
    intro g _
    apply (block (literal G) Finset.univ).smul_mem
    unfold block
    exact Submodule.subset_span ⟨Sum.inl g,Finset.mem_univ _,rfl⟩
  rw [rowRank,top,finrank_top,(coordinates G).finrank_eq,Module.finrank_pi]

end Cap
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
