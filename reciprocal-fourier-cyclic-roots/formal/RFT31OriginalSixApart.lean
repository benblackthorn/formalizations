module

public import RFT31OriginalSixCandidate
public import RFT31CanonicalPartition
public import RFT31EighteenInteger

public section

namespace RFT31.OriginalSix.Pilot.FaceBridge

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle
open Legendre.Kary.Signed.Laurent.FourierNewton.Roster
open Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth
open Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Action.Eighteen
open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open ThreePower.Circle.Finite29.Dephase Mod60

/-- Separation of the serial targets, conditional on the actual cross and
upper-triangle exclusions. No identification of a historical labelling. -/
theorem candidate_apart {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 60)
    (hx : Displayed.ByLeaders.exclusions SixInputs.X) :
    apart (asList (Mod60.display ζ candidate18)) := by
  have read (j : Target) :
      candidate18.target j = Displayed.ByLeaders.chosen SixInputs.X (serial18.symm j) := by
    rw [← extra_exact, ← Displayed.ByLeaders.sourceSlot candidate18,
      ← literally_picked, serial18.apply_symm_apply]
  apply (integerApart (B := candidate18) hζ target_narrow).mpr
  intro i j hit
  rw [read i, read j] at hit
  exact serial18.symm.injective
    ((Displayed.ByLeaders.blocks_iff (X := SixInputs.X) extra_narrow).mp hx _ _ hit)

end RFT31.OriginalSix.Pilot.FaceBridge
