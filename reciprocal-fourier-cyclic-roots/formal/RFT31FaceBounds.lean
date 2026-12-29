module

public import RFT31FaceTable

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Displayed

open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open ThreePower.Circle ThreePower.Circle.Finite29.Dephase
open Mod60 Action.Eighteen TorsionPoint

variable {ζ : ℂ} {B : Inventory}

theorem boundedOrder {m : ℕ} (hm : ShortWindow.inList m) : m < 391 := by
  rcases hm.1 with h | h | h
  · have := Nat.le_of_dvd (by decide : 0 < 234) h
    omega
  · have := Nat.le_of_dvd (by decide : 0 < 312) h
    omega
  · exact Nat.lt_succ_of_le (Nat.le_of_dvd (by decide : 0 < 390) h)

theorem checked (h : support ζ B) : directChecks (asList (display ζ B)) := by
  intro i b m hm z hz S hn hu r hp hr
  let q : Fin 391 := ⟨m,boundedOrder hm⟩
  have one (rev : Bool) (hv : rev = true → 3 ∣ m) :
      (∑ k ∈ S, powers ζ (B.extra i) b q rev k) ≠ ((26 : ℕ) : ℂ) * (r : ℂ) := by
    have ht : test q rev := ⟨hm.1,hm.2,hv⟩
    simpa only [Nat.cast_ofNat] using h i b q rev ht S hn hu ⟨r,hr⟩ hp
  rcases hz with rfl | ⟨hd,rfl⟩
  · exact one false (by intro he; cases he)
  · exact one true (fun _ => hd)

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Displayed
