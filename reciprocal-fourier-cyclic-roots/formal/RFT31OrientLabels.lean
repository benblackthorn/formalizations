module

public import RFT31GraphFourier
public import RFT31WindowColors
import RFT31CircleOrder

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.ShortWindow

open CongruenceTorus

variable {t ω : ℂ} {a : ℕ} {V : Chart 26}

/-- Multiply a frequency index by a residue modulo 26. -/
abbrev moveLabel (a : ℕ) (k : ZMod 26) : ZMod 26 := (a : ZMod 26) * k

theorem labelInjective (hu : a.Coprime 4680) : Function.Injective (moveLabel a) := by
  let u := ZMod.unitOfCoprime a (hu.of_dvd_right (by decide : 26 ∣ 4680))
  intro k j h
  change (u : ZMod 26) * k = (u : ZMod 26) * j at h
  have h' := congrArg (fun z : ZMod 26 => (↑(u⁻¹) : ZMod 26) * z) h
  exact (u.inv_mul_cancel_left k).symm.trans (h'.trans (u.inv_mul_cancel_left j))

theorem characterMoves (hw : IsPrimitiveRoot ω 26) (a : ℕ) (k h : ZMod 26) :
    character ω k h ^ a = character ω (moveLabel a k) h := by
  have hm : moveLabel a k = ((k.val*a : ℕ) : ZMod 26) := by
    change (a : ZMod 26) * k = _
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, mul_comm]
  unfold character
  rw [pow_flip (ω ^ k.val) h.val a, ← pow_mul ω k.val a, hm,
    ZMod.val_natCast, periodic hw.pow_eq_one]

theorem timeFixed (hv : narrow 0 2 V) (ha : a%6 = 1) (t : ℂ) (j : ZMod 26) :
    atPhase V t j ^ a = atPhase V (t^a) j := by
  have hs : V.start j ^ 6 = 1 := hv.1.2 j
  have he : V.start j ^ a = V.start j := by
    rw [← periodic hs a, ha, pow_one]
  unfold atPhase
  rw [mul_pow, he, pow_flip t]

theorem universalPower (ht : window t) : t ^ 4680 = 1 := by
  rcases ht with h|h|h
  · exact enlarged h (by decide)
  · exact enlarged h (by decide)
  · exact enlarged h (by decide)

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.ShortWindow
