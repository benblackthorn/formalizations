module

public import Cyc22EraseSegrePanelPolynomial
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior.Spread
open scoped BigOperators Classical

/- Only panels with nonempty proper time side are needed. A nonempty
   purely frequency panel has nonzero integer total automatically.
   The factor X excludes the undeformed parameter itself. -/
/-- Nonempty proper row subset paired with an arbitrary column subset. -/
abbrev PanelIndex := {I : Finset G // I.Nonempty ∧ I ≠ Finset.univ} × Finset G

/-- Charge polynomial associated with a panel of rows and columns. -/
@[expose] def panelFactor (p : PanelIndex) : Param := chargePolynomial p.1.val p.2
/-- Product of the parameter and all panel charge polynomials. -/
@[expose] def barrier : Param := Polynomial.X * ∏ p : PanelIndex, panelFactor p

theorem barrier_divides {I : Finset G} (pos : I.Nonempty) (prop : I ≠ Finset.univ)
    (J : Finset G) : ∃ P : Param, barrier = chargePolynomial I J * P := by
  let p : PanelIndex := (⟨I,pos,prop⟩,J)
  refine ⟨Polynomial.X * ∏ b ∈ Finset.univ.erase p, panelFactor b,?_⟩
  rw [barrier,← Finset.mul_prod_erase Finset.univ panelFactor (Finset.mem_univ p),
    mul_left_comm]; rfl

theorem barrier_zero : ev (0 : ℂ) barrier = 0 := by
  rw [barrier,map_mul,show ev (0 : ℂ) Polynomial.X = 0 from Polynomial.aeval_X (0 : ℂ),zero_mul]

theorem barrier_nonzero : barrier ≠ 0 := by
  apply mul_ne_zero Polynomial.X_ne_zero
  apply Finset.prod_ne_zero_iff.mpr
  intro p _
  exact nonzero_panel p.1.property.1 p.1.property.2 p.2

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior.Spread
end
