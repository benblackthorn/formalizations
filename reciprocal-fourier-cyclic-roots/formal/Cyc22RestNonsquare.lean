module

public import Cyc22RestMoments

/-! Three distinct row labels cannot annihilate all four weighted moments. -/

public section

open Cyc22.Eleven.Fixture.Transport.Cover.Moment renaming e2 → quad

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

variable {a x y z : F}

theorem second_live (hx : holes a x ≠ 0) (hxy : x ≠ y) (hxz : x ≠ z)
    (h0 : mu a x y z 0 = 0) (h1 : mu a x y z 1 = 0) : mu a x y z 2 ≠ 0 := by
  intro h2
  apply mul_ne_zero (mul_ne_zero hx (sub_ne_zero.mpr hxy)) (sub_ne_zero.mpr hxz)
  calc
    _ = mu a x y z 2 - (y+z) * mu a x y z 1 + y*z * mu a x y z 0 := by
      unfold mu
      ring
    _ = 0 := by rw [h2, h1, h0]; ring

theorem tenth_power {w : F} (hw : w ≠ 0) : w^10 = 1 := by
  apply mul_right_cancel₀ hw
  calc
    _ = w^11 := by ring
    _ = 1*w := by rw [one_mul]; exact ZMod.pow_card w

private theorem nonsquare (ha : a ≠ 0) (x : F) : 2*x^2 ≠ 3*a^2 := by
  intro h
  have hx : x ≠ 0 := by
    intro he
    rw [he, zero_pow (by decide : 2 ≠ 0), mul_zero] at h
    exact (mul_ne_zero (by decide : (3 : F) ≠ 0) (pow_ne_zero 2 ha)) h.symm
  have ht := congrArg (fun v : F => v^5) h
  change (2*x^2)^5 = (3*a^2)^5 at ht
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, tenth_power hx, tenth_power ha,
    mul_one, mul_one] at ht
  exact (by decide : (2 : F)^5 ≠ 3^5) ht

private theorem opposite (ha : a ≠ 0) {v w : F} (hs : v+w = 0)
    (h : v^2+w^2 = 3*a^2) : False := by
  apply nonsquare ha v
  calc
    _ = v^2+w^2 + (v-w)*(v+w) := by ring
    _ = _ := by rw [hs, mul_zero, add_zero, h]

theorem third_live (ha : a ≠ 0) (h0 : mu a x y z 0 = 0)
    (h1 : mu a x y z 1 = 0) (h2 : mu a x y z 2 ≠ 0) : mu a x y z 3 ≠ 0 := by
  intro h3
  have hs : x+y+z = 0 := by
    refine (mul_eq_zero.mp (show (x+y+z)*mu a x y z 2 = 0 from ?_)).resolve_right h2
    calc
      _ = mu a x y z 3 + quad x y z*mu a x y z 1 - x*y*z*mu a x y z 0 := by
        unfold mu quad
        ring
      _ = 0 := by rw [h3, h1, h0]; ring
  have hz : 3*(x*y*z) = 0 := by
    calc
      _ = mu a x y z 1 - (x+y+z)*(x^2+y^2+z^2-quad x y z-a^2) := by
        unfold mu holes quad
        ring
      _ = 0 := by rw [h1, hs]; ring
  have hq : x^2+y^2+z^2 = 3*a^2 := by
    calc
      _ = mu a x y z 0 + 3*a^2 := by unfold mu holes; ring
      _ = _ := by rw [h0, zero_add]
  have hp := (mul_eq_zero.mp hz).resolve_left (by decide)
  rcases mul_eq_zero.mp hp with hxy | he
  · rcases mul_eq_zero.mp hxy with he | he
    · rw [he, zero_add] at hs
      rw [he, zero_pow (by decide : 2 ≠ 0), zero_add] at hq
      exact opposite ha hs hq
    · rw [he, add_zero] at hs
      rw [he, zero_pow (by decide : 2 ≠ 0), add_zero] at hq
      exact opposite ha hs hq
  · rw [he, add_zero] at hs
    rw [he, zero_pow (by decide : 2 ≠ 0), add_zero] at hq
    exact opposite ha hs hq

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble
