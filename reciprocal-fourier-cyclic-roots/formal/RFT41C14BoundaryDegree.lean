module

public import RFT41C14BoundaryClear
public import RFT41C14GraphLength
public import RFT51C14ProductRead

public section

/- No supplied support assertion or degree. The multiplication signs
   and the original word indices belong to ProductFourteen.displayed.
   This does not identify an external p.Scheme or its CoordRing. -/
noncomputable section
namespace RF.T41.Fourteen.PhysicalLength.Nonresonant.Test
open RF.T41.Fourteen.PhysicalLength.Chirp
open scoped Classical

variable {q : ℂ}

open CyclicLocalizationFragment
open CyclicLocalizationFragment.LogChart
open RF.T41.Fourteen.PhysicalLength.Chirp.Isolate.Trim

theorem time_degree (hq : IsPrimitiveRoot q 14) :
    Module.Finite ℂ (TimeZero 14 q) ∧
    (Module.finrank ℂ (TimeZero 14 q) : ℤ) = -sum14 q :=
  Physical.time_degree hq.pow_eq_one (no_support hq)

theorem product_degree (hq : IsPrimitiveRoot q 14) :
    Module.Finite ℂ (PolyRaw 14 ⧸ ProductFourteen.displayed) ∧
    (Module.finrank ℂ (PolyRaw 14 ⧸ ProductFourteen.displayed) : ℤ) = -sum14 q := by
  obtain ⟨fin,dim⟩ := time_degree hq
  let : Module.Finite ℂ (TimeZero 14 q) := fin
  let E := ProductFourteen.equivalence hq
  refine ⟨Module.Finite.of_surjective E.symm.toLinearEquiv.toLinearMap E.symm.surjective,?_⟩
  rw [E.toLinearEquiv.finrank_eq]
  exact dim

end RF.T41.Fourteen.PhysicalLength.Nonresonant.Test
