module

public import RFT31SignedActionFrames
public import RFT31SignedActionTurns
import RFT31MotionTurn
import RFT31FifthRotation

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Action

open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open ThreePower.Circle ThreePower.Circle.Finite29.Dephase

variable {F G H : Presentation}

theorem shortClean (h : short F) : clean F :=
  fun _ ht b => ⟨h.1 _ ht b,neverZero h ht b⟩

theorem relatedRefl (hF : clean F) : related F F := by
  refine ⟨plainTurn,plainFrame,fun t ht => ?_⟩
  rw [turnPlain]
  exact (plainView (fun b => (hF t ht b).1)).symm

theorem relatedSymm (hF : clean F) (h : related F G) : related G F := by
  obtain ⟨p,g,hp⟩ := h
  refine ⟨reverseTurn p,inverse g,fun t ht => ?_⟩
  rw [hp _ (turnNorm (reverseTurn p) ht),turnReverse]
  exact (inverseView g (fun b => (hF t ht b).1) (fun b => (hF t ht b).2)).symm

theorem relatedTrans (hF : clean F) (h : related F G) (k : related G H) : related F H := by
  obtain ⟨p,g,hp⟩ := h
  obtain ⟨q,l,hq⟩ := k
  refine ⟨joined p q,compose g l,fun t ht => ?_⟩
  rw [hq t ht,hp _ (turnNorm q ht),turnJoin]
  exact composeView g l (fun b => (hF _ (turnNorm (joined p q) ht) b).2)

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Action
