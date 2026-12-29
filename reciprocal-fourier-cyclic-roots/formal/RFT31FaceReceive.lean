module

public import RFT31FaceSamples
public import RFT31FaceBounds
import RFT31EighteenInteger
import RFT31FifthSigned

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Displayed

open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open ThreePower.Circle ThreePower.Circle.Finite29.Dephase
open Mod60 Action.Eighteen TorsionPoint

theorem readTable {ζ : ℂ} {B : Inventory} (hζ : IsPrimitiveRoot ζ 60)
    (h : table B) :
    let D := asList (display ζ B)
    sampleGate D ∧ (∀ j, short (D.circle j)) ∧ compressedRead D (ζ ^ 12) := by
  refine ⟨⟨third hζ,fun i => sixSamples hζ (h.1 i).1 (h.1 i).2⟩,
    fun j => shortSigned (valid hζ (h.2.1 j)),?_⟩
  exact (integerTable hζ B).mp h.2.2

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Displayed
