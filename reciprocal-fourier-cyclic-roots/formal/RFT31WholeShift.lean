module

public import RFT31WholeOdd
public import RFT31WholeQuarter

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Ternary

open CongruenceTorus CongruenceTorus.Indexed ThreePower ThreePower.Amplitude
open scoped Classical

variable {ω : ℂ}

variable {B x v : ZMod 20 → ℂ}

theorem last_two (H : Excursion ω B x v prim20) (hω : IsPrimitiveRoot ω 20)
    (ht : tones ω v = prim20) (z : ZMod 20) :
    20 * deltaPair x v z = 2 * (ray ω x z 5 + ray ω x z 15) := by
  have h := H.odd (Q := {5,15}) hω rfl ht (by decide) z
  rw [Finset.sum_insert (by decide),Finset.sum_singleton] at h
  simpa only [Nat.cast_ofNat] using h

theorem opposite_rays (H : Excursion ω B x v prim20) (hω : IsPrimitiveRoot ω 20)
    (ht : tones ω v = prim20) :
    ∃ z : ZMod 20, ray ω x z 15 = -ray ω x z 5 := by
  obtain ⟨z,hz⟩ := H.zero_difference (H.anti hω rfl (by decide))
  have he := last_two H hω ht z
  rw [hz,mul_zero] at he
  exact ⟨z, by linear_combination -he/2⟩

theorem equal_rays (H : Excursion ω B x v prim20) (hω : IsPrimitiveRoot ω 20)
    {z : ZMod 20} (he : ray ω x z 15 = -ray ω x z 5) :
    profile ω B 5 = profile ω B 15 := by
  rw [← H.ray_power hω z 5,← H.ray_power hω z 15,he,mass,mass,map_neg,neg_mul_neg]

theorem earlier_ray (H : Excursion ω B x v prim20) (hω : IsPrimitiveRoot ω 20)
    (ht : tones ω v = prim20) {z : ZMod 20} (he : ray ω x z 15 = -ray ω x z 5) :
    5 * deltaPair x v (z-1) = character ω (5 : ZMod 20) 1 * ray ω x z 5 := by
  have h := last_two H hω ht (z-1)
  rw [ray_previous hω x z 5,ray_previous hω x z 15,he,(quarter_step hω).2] at h
  linear_combination h/4

theorem odd_price (H : Excursion ω B x v prim20) (hω : IsPrimitiveRoot ω 20)
    (ht : tones ω v = prim20) {z : ZMod 20} (he : ray ω x z 15 = -ray ω x z 5) :
    profile ω B 5 = 25 * mass (deltaPair x v (z-1)) := by
  have h := congrArg mass (earlier_ray H hω ht he)
  have h5 : mass 5 = 25 := by
    have hs : (starRingEnd ℂ) 5 = 5 := by
      simpa only [Nat.cast_ofNat] using map_natCast (starRingEnd ℂ) 5
    rw [mass,hs]
    norm_num
  rw [mass_mul,mass_mul,char_mass hω,one_mul,h5,H.ray_power hω] at h
  exact h.symm

end Legendre.Kary.Signed.Laurent.FourierNewton.Ternary
