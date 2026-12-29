module

public import RFT31EighteenStatement
public import RFT31FaceSets
import RFT31PointResult
import RFT31EighteenResult
import RFT31FifthSigned
import RFT31MotionResult

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Displayed

open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open ThreePower.Circle ThreePower.Circle.Finite29.Dephase
open Mod60 Action.Eighteen TorsionPoint

variable {D : Lists} {F : Presentation} {ω z : ℂ}

theorem actualOrbit (hs : short F) (h : ∀ t, IsOfFinOrder t → torsionEnds (F t)) :
    onOrbit F := by
  intro X hX ht
  exact fixedRead ((fromParameters hs h).1 X hX ht)

theorem actualMark (hs : short F) (hw : IsPrimitiveRoot ω 26)
    (h : ∀ t, IsOfFinOrder t → fullEnds ω (F t)) : opposite F ω :=
  ⟨fun t ht => fullRead (h t ht),fun X hm hx => fullRead (marked hs hw h X hm hx)⟩

theorem actualOutside (h : atPresentation F ω) : outside ω F := by
  obtain ⟨E,hE,he⟩ := h.2
  exact ⟨fun t ht hn => fullRead ((h.1 t ht).2 hn),
    E,hE,fun t ht hn => fullRead (he t ht hn)⟩

/-- Ordinary torsion finiteness and both marked conclusions are
independent of the remaining spectral tests. -/
theorem afterRead (hz : IsPrimitiveRoot z 5) (hs : sampleGate D)
    (ht : ∀ j, short (D.circle j)) (hr : compressedRead D z) :
    each D onOrbit ∧ ∀ ω : ℂ, IsPrimitiveRoot ω 26 →
      opposite (started 16 D.third) ω ∧ opposite (D.circle D.opposite) ω ∧
      (directChecks D → each D (outside ω)) := by
  obtain ⟨hsu,hma⟩ := compressedTorsion hz hs ht hr
  refine ⟨⟨fun i => actualOrbit (shortSource hs i) (hsu.1 i),
    fun j => actualOrbit (ht j) (hsu.2 j)⟩,?_⟩
  intro ω hw
  refine ⟨actualMark (shortStart hs.1 _) hw (actualOpposite hs.1 hw),
    actualMark (ht _) hw (hma _ hw).1,?_⟩
  intro hg
  obtain ⟨hu,hc,_⟩ := (compressedFull hz hs ht hr hg).2.2 ω hw
  exact ⟨fun i => actualOutside (hu i).1,fun j => actualOutside (hc j).1⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Displayed
