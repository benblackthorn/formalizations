module

public import RFT31FaceSix
import RFT31Mod60Compare
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Displayed

open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open ThreePower.Circle ThreePower.Circle.Finite29.Dephase
open Mod60 Action.Eighteen TorsionPoint

variable {ζ : ℂ} {X : Digits}

theorem specialization (hζ : IsPrimitiveRoot ζ 60)
    (X : Digits) (a : Fin 6) (b : Bool) (j : Time) :
    Further.signed (raw ζ X) b ((ζ ^ 10) ^ a.val) j =
      (ζ ^ 10) ^ sampleDigit X a b j := by
  have hn := (sixth hζ).ne_zero (by decide)
  change (ζ ^ 10) ^ X.color b j * ((ζ ^ 10) ^ a.val) ^ X.height b j = _
  rw [sampleDigit,zpow_add₀ hn,zpow_mul,zpow_natCast,zpow_natCast]

theorem atLag (hζ : IsPrimitiveRoot ζ 60)
    (X : Digits) (a : Fin 6) (b : Bool) (h : Time) :
    evaluate (ζ ^ 10) (signedLag X a b h) =
      CongruenceTorus.lag (Further.signed (raw ζ X) b ((ζ ^ 10) ^ a.val)) h := by
  rw [signedLag,map_sum,CongruenceTorus.lag]
  apply Finset.sum_congr rfl
  intro j _
  rw [atCode (sixth hζ),zpow_sub₀ ((sixth hζ).ne_zero (by decide)),
    specialization hζ,specialization hζ]

theorem sixSamples (hζ : IsPrimitiveRoot ζ 60) (hn : Mod60.narrow X)
    (hs : samples X) : Further.samples (raw ζ X) := by
  have hc := valid hζ hn
  refine ⟨hc.1,hc.2,?_⟩
  intro t ht h hh
  obtain ⟨a,ha,rfl⟩ := (sixth hζ).eq_pow_of_pow_eq_one ht
  let k : Fin 6 := ⟨a,ha⟩
  change CongruenceTorus.lag (Further.signed (raw ζ X) false ((ζ ^ 10) ^ k.val)) h +
    CongruenceTorus.lag (Further.signed (raw ζ X) true ((ζ ^ 10) ^ k.val)) h = -2
  rw [← atLag hζ X k false, ← atLag hζ X k true, ← map_add,hs k h hh]
  simp [evaluate]

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Displayed
