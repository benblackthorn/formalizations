module

public import RFT31OriginalSixCandidate
public import RFT31EighteenDescent
import RFT31SignedActionVerified
import RFT31SignedActionResult

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot.FaceBridge

open Legendre.Kary.Signed.Laurent.FourierNewton.Roster
open Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth
open Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Action.Eighteen

/-- Serial index of the block containing the given input. -/
def route18 (i : Origin) : Target := serial18 (block i)

theorem route_pick18 (k : Blocks) : route18 (pick k) = serial18 k :=
  congrArg (fun a : Blocks => serial18 a) (Action.Eighteen.retract k)

theorem route_onto18 : Function.Surjective route18 := by
  intro t
  refine ⟨pick (serial18.symm t), ?_⟩
  rw [route_pick18,serial18.apply_symm_apply]

theorem route_anchor18 : route18 (.inl 16) = candidate18.opposite :=
  congrArg (fun a : Blocks => serial18 a) Action.Eighteen.role.1

/-- The nominated move goes from the leader to the input. The displayed
direction is the reverse, and uses the width of each original digit record. -/
theorem route_direct18 (i : Origin) :
    Mod60.direct (Mod60.input candidate18 i) (candidate18.target (route18 i)) := by
  unfold route18
  rw [literally_picked]
  cases i with
  | inl j =>
    exact Action.digitSymm (indexed_narrow (Action.leader (Action.part j)))
      (indexed_narrow j) (Action.fromLeader j)
  | inr j =>
    exact ⟨stay60, stay_accepted (candidate18.extra j)⟩

/-- All original addresses map onto the candidate targets. No separation
of distinct target orbits or historical identification is asserted. -/
theorem candidate_directions : Mod60.directions candidate18 :=
  ⟨route18, route_onto18, route_anchor18, route_direct18⟩

end RFT31.OriginalSix.Pilot.FaceBridge
