module

public import Cyc22L198Together
public import Cyc22L198CentralRowsInterface
public import RFT41C22LiteralPositive

public section

/- Compare the actual forward cyclic equations and the full central
   algebra. The product relation makes the coordinates invertible;
   neither a radical nor a replacement by point sets is used. -/
namespace RF.CyclicRootRoles.ProductNet
open At22
open At22.CompareAtlas (exact_ideal restrict_center)
open Cyc22.LengthInterface (cyclicRows22 cyclicRows22Equiv)

/-- Algebra equivalence between the cyclic twenty-two-root ring and the central critical fibre. -/
noncomputable def centralChart : Ring22 ≃ₐ[ℂ] Fibre central := by
  change (MvPolynomial (ZMod 22) ℂ ⧸ Ideal.span cyclicRows22) ≃ₐ[ℂ]
    (Chart ⧸ criticalIdeal central)
  rw [exact_ideal central, restrict_center]
  have hq : IsPrimitiveRoot zeta 22 := by
    simpa [zeta] using Complex.isPrimitiveRoot_exp 22 (by decide)
  exact cyclicRows22Equiv hq

theorem length_iff (n : ℕ) : Length22 n ↔ fibreLength central n := by
  let E := centralChart.toLinearEquiv
  constructor
  · rintro ⟨fin,len⟩
    let : Module.Finite ℂ Ring22 := fin
    exact ⟨Module.Finite.of_surjective E.toLinearMap E.surjective,
      E.finrank_eq.symm.trans len⟩
  · rintro ⟨fin,len⟩
    let : Module.Finite ℂ (Fibre central) := fin
    exact ⟨Module.Finite.of_surjective E.symm.toLinearMap E.symm.surjective,
      E.finrank_eq.trans len⟩

end RF.CyclicRootRoles.ProductNet
