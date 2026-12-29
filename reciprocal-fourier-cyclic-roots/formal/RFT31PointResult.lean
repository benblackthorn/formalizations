module

public import RFT31PointRecover
import RFT31MotionFull

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.TorsionPoint

open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open ThreePower.Circle ThreePower.Circle.Finite29.Dephase

variable {F : Presentation} {ω : ℂ}

/-- The torsion-point assertion of Theorem 3.1 and its one-shore consequence. No assumption of
finite order on a parameter representing the given physical point. -/
theorem fromParameters (hF : short F)
    (h : ∀ s : ℂ, IsOfFinOrder s → torsionEnds (F s)) :
    points F ∧ shores F := by
  constructor
  · rintro _ ⟨t,hu,g,rfl⟩ hx
    obtain ⟨s,hs,he⟩ := bothRows hF g hu hx
    rw [he]
    exact movedTorsion g (h s hs)
  · rintro _ ⟨t,hu,g,rfl⟩ b hx
    obtain ⟨s,hs,he⟩ := oneRow hF g hu hx
    rw [he]
    exact (movedTorsion g (h s hs) b).2.2.2

theorem marked (hF : short F) (hw : IsPrimitiveRoot ω 26)
    (h : ∀ s : ℂ, IsOfFinOrder s → fullEnds ω (F s)) :
    atMarked F ω := by
  rintro _ ⟨t,hu,g,rfl⟩ hx
  obtain ⟨s,hs,he⟩ := bothRows hF g hu hx
  rw [he]
  exact movedFull hw g (h s hs)

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.TorsionPoint
