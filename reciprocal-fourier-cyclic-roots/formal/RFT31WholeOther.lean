module

public import RFT31WholeStatement
public import RFT31PrimitiveAnti
public import RFT31PeelRoot

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Ternary

open CongruenceTorus CongruenceTorus.Indexed ThreePower ThreePower.Amplitude
open scoped Classical

variable {n : ℕ} [NeZero n] {K : Subfield ℂ} {ω : ℂ} {B : ZMod n → ℂ}
variable {A x v : ZMod n → ℂ}

variable {P : Finset (ZMod n)}

theorem Excursion.vanish_other (H : Excursion ω B x v P) {z : ZMod n}
    (hz : v z ≠ 0) : (x-v) z = 0 := by
  rw [Pi.sub_apply,(H.letters z).resolve_left hz,sub_self]

theorem Excursion.zero_difference (H : Excursion ω B x v P)
    (hh : alternatingHalf v) : ∃ z, deltaPair x v z = 0 := by
  obtain ⟨z,hz⟩ := H.inhabited
  have hn := present.mp hz
  have hm : v (z+middle n) ≠ 0 := by rw [hh z]; exact neg_ne_zero.mpr hn
  exact ⟨z,by rw [deltaPair,H.vanish_other hn,H.vanish_other hm,sub_self]⟩

theorem Excursion.integral_difference (H : Excursion ω B x v P) (z : ZMod n) :
    IsIntegral ℤ (mass (deltaPair x v z)) := by
  rw [mass,deltaPair,map_sub]
  exact ((sparse_integral (H.other z)).sub (sparse_integral (H.other _))).mul
    ((sparse_integral (sparse_star (H.other z))).sub (sparse_integral (sparse_star (H.other _))))

theorem char_mass (hω : IsPrimitiveRoot ω n) (k j : ZMod n) :
    mass (character ω k j) = 1 := by
  apply torsion_unit
  apply isOfFinOrder_iff_pow_eq_one.mpr
  refine ⟨n,NeZero.pos n,?_⟩
  rw [character,pow_flip _ j.val n,pow_flip ω k.val n,hω.pow_eq_one,one_pow,one_pow]

theorem Excursion.ray_power (H : Excursion ω B x v P) (hω : IsPrimitiveRoot ω n)
    (z k : ZMod n) : mass (ray ω x z k) = profile ω B k := by
  rw [ray,mass_mul,char_mass hω,one_mul,← H.spectrum,profile_eq hω H.original,mass,energy]

theorem ray_previous (hω : IsPrimitiveRoot ω n) (x : ZMod n → ℂ) (z k : ZMod n) :
    ray ω x (z-1) k = character ω k 1 * ray ω x z k := by
  rw [ray,ray,show -(z-1) = 1 + -z by rw [neg_sub,sub_eq_add_neg],
    character_add hω,mul_assoc]

end Legendre.Kary.Signed.Laurent.FourierNewton.Ternary
