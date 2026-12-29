module

public import RFT31LagKeyLocal
import RFT31MotionLags

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Mod60.LagKey

open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open ThreePower.Circle ThreePower.Circle.Finite29.Dephase

variable {X Y : Digits} {m : Move60} {ζ : ℂ}

theorem positions (m : Move60) (b : Bool) (d : Time) :
    ∃ f : Time ≃ Time, ∀ j, f j = anchor m b d j := by
  cases he : m.frame.rev b
  · refine ⟨plus m.frame.time (m.frame.shift b),fun j => ?_⟩
    simp only [anchor,he,Bool.false_eq_true,ite_false]; rfl
  · refine ⟨minus m.frame.time (m.frame.shift b) d,fun j => ?_⟩
    simp only [anchor,he,ite_true]; rfl

theorem signatures (hx : narrow X) (hy : narrow Y) (h : direct X Y) :
    sameSignatures X Y := by
  obtain ⟨m,hm⟩ := h
  refine ⟨m.frame.time,m.frame.swap,fun d b => ?_⟩
  obtain ⟨f,hf⟩ := positions m b d
  refine ⟨f,fun j => ?_⟩
  rw [hf]
  exact preservedSymbol hx hy hm b d j

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Mod60.LagKey
