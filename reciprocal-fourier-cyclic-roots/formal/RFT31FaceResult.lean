module

public import RFT31FaceKnown
public import RFT31FaceCircles
public import RFT31FaceReceive
import RFT31Mod60Phase

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Displayed

open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open ThreePower.Circle ThreePower.Circle.Finite29.Dephase
open Mod60 Action.Eighteen TorsionPoint

theorem applyInventory {ζ : ℂ} {B : Inventory} (hζ : IsPrimitiveRoot ζ 60)
    (h : table B) : circles ζ B := by
  obtain ⟨hs,ht,hr⟩ := readTable hζ h
  obtain ⟨ha,hb⟩ := afterRead (fifth hζ) hs ht hr
  refine ⟨ha,?_⟩
  intro ω hw
  obtain ⟨hp,hq,hsup⟩ := hb ω hw
  exact ⟨hp,hq,fun hg => hsup (checked hg)⟩

/-- The first two branches have no roster premise. The circle branch
still requires the historical signed inventory and its finite checks. -/
theorem allConductorFixedShore : claim :=
  ⟨throughFortyFour,knownNinth,fun _ hζ _ h => applyInventory hζ h⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Displayed
