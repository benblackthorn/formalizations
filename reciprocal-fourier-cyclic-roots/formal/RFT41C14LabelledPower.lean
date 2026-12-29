module

public import RFT41C14ReducedRows

public section

noncomputable section
namespace RF.T41.Fourteen.PhysicalLength
open CyclicLocalizationFragment.LogChart

/-- The old row itself uses the residue of j*i, with positive sign. -/
theorem central_power14 (q : ℂ) : CentralPower14 q := by
  intro j i
  change algebraMap ℂ ℂ (q ^ (j * i).val) = _
  rfl

end RF.T41.Fourteen.PhysicalLength
