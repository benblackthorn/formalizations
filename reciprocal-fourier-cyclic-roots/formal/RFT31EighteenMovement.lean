module

public import RFT31SignedActionEquivalence

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Action.Eighteen

open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open ThreePower.Circle ThreePower.Circle.Finite29.Dephase

variable {F G H : Presentation} {D : Lists}

theorem moving_of_fixed (h : related F G) : tracked F G := by
  obtain ⟨p,g,hg⟩ := h
  exact ⟨p,fun t ht => ⟨g,hg t ht⟩⟩

theorem same (hF : clean F) : tracked F F :=
  moving_of_fixed (relatedRefl hF)

theorem back (hF : clean F) (h : tracked F G) : tracked G F := by
  obtain ⟨p,hp⟩ := h
  refine ⟨reverseTurn p,fun t ht => ?_⟩
  obtain ⟨g,hg⟩ := hp _ (turnNorm (reverseTurn p) ht)
  refine ⟨inverse g,?_⟩
  rw [hg,turnReverse]
  exact (inverseView g (fun b => (hF t ht b).1) (fun b => (hF t ht b).2)).symm

theorem onward (hF : clean F) (h : tracked F G) (k : tracked G H) : tracked F H := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  refine ⟨joined p q,fun t ht => ?_⟩
  obtain ⟨g,hg⟩ := hp _ (turnNorm q ht)
  obtain ⟨l,hl⟩ := hq t ht
  refine ⟨compose g l,?_⟩
  rw [hl,hg,turnJoin]
  exact composeView g l (fun b => (hF _ (turnNorm (joined p q) ht) b).2)

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Action.Eighteen
