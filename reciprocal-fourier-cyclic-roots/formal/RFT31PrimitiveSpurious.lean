module

public import RFT31PrimitiveOrbit

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Ternary

open CongruenceTorus CongruenceTorus.Indexed ThreePower ThreePower.Amplitude
open scoped Classical

variable {n : ℕ} [NeZero n] {K : Subfield ℂ} {ω : ℂ} {B : ZMod n → ℂ}
variable {A x v : ZMod n → ℂ}

theorem no_six {u : integers K} (hu : silent 3 u)
    (he : (6 : integers K) * u = 1920) : False := by
  have hh : u = ((320 : ℕ) : integers K) := by
    apply mul_left_cancel₀ (by norm_num : (6 : integers K) ≠ 0)
    rw [he]
    norm_num
  have h := natural_silence (m := 320) Nat.prime_three hu
    (by rw [hh]; exact map_natCast (integers K).subtype _)
  exact (by decide : ¬3 ∣ 320) h

theorem no_seven {u : integers K} (he : (7 : integers K) * u = 1920) : False := by
  have hs : silent 7 ((7 : integers K)*u) := by
    intro I _ hI
    exact I.mul_mem_right u (by simpa only [Nat.cast_ofNat] using hI)
  have h := natural_silence (m := 1920) (by decide : Nat.Prime 7) hs (by
    change (integers K).subtype ((7 : integers K) * u) = _
    rw [he]
    exact map_natCast (integers K).subtype 1920)
  exact (by decide : ¬7 ∣ 1920) h

theorem Excursion.not_twelve {B x v : ZMod 20 → ℂ}
    (H : Excursion ω B x v prim20) (D : Model K ω B) (hr : motions K (3*20))
    (hω : IsPrimitiveRoot ω 20) (hb : fixedOrder B 3) (he : (occupied v).card = 12)
    (ht : (tones ω v).card = 6 ∨ (tones ω v).card = 7) : False := by
  have h := H.average20 D hr hω hb
  rcases ht with ht|ht
  · rw [ht,he] at h
    apply no_six (quiet_set D hω hb prim20 (by decide))
    norm_num at h ⊢
    exact h
  rw [ht,he] at h
  apply no_seven (u := ∑ k ∈ prim20, readW D k)
  norm_num at h ⊢
  exact h

end Legendre.Kary.Signed.Laurent.FourierNewton.Ternary
