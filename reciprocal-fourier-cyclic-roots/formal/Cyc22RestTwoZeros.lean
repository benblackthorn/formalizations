module

public import Cyc22RestNonsquare

/-! Two distinct shared zeros contradict the alternating cofactor identity. -/

public section

open Cyc22.Eleven.Fixture.Transport.Cover.Moment renaming e2 → quad

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

theorem two_zeros {q : C22ProjectiveRoot} {a i j k x y z t w : F}
    (ha : a ≠ 0) (hc : i+j+k = 0) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hx : holes a x ≠ 0) (hxy : x ≠ y) (hxz : x ≠ z) (htw : t ≠ w)
    (ht : combine (capWave q) a i j k x y z t = 0)
    (hw : combine (capWave q) a i j k x y z w = 0) : False := by
  have hl := link_ne ha hij hik hjk
  have h0 : mu a x y z 0 = 0 := by
    have he := zero_powers ht 3
    rw [third_sum hc] at he
    exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by decide) hl)
  have h1 : mu a x y z 1 = 0 := by
    have he := zero_powers ht 4
    have hf := zero_powers hw 4
    rw [fourth_sum hc] at he hf
    have hp := mul_sub (12 * link a i j k * mu a x y z 1) t w
    rw [he, hf, sub_zero] at hp
    have hb := (mul_eq_zero.mp hp).resolve_right (sub_ne_zero.mpr htw)
    exact (mul_eq_zero.mp hb).resolve_left (mul_ne_zero (by decide) hl)
  have h2 := second_live hx hxy hxz h0 h1
  have h3 := third_live ha h0 h1 h2
  have hs (r : F) (hr : combine (capWave q) a i j k x y z r = 0) :
      6*r^2 = quad i j k := by
    have he := zero_powers hr 5
    rw [fifth_sum hc, h0, mul_zero, sub_zero] at he
    have hb := (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by decide) hl)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hb).resolve_right h2)
  have htq := hs t ht
  have hwq := hs w hw
  have htw' : w = -t := by
    have he : 6*(t-w)*(w+t) = 0 := by
      calc
        _ = 6*t^2 - 6*w^2 := by ring
        _ = 0 := by rw [htq, hwq, sub_self]
    have hb := (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by decide) (sub_ne_zero.mpr htw))
    calc
      w = w+t-t := by ring
      _ = -t := by rw [hb, zero_sub]
  have hn : t ≠ 0 := by
    intro he
    exact htw (by rw [htw', he, neg_zero])
  have hf := sixth_sum hc a x y z t
  have hneg := zero_powers hw 6
  rw [htw'] at hneg
  rw [zero_powers ht 6, hneg, sub_zero, h1, mul_zero, sub_zero, ← htq] at hf
  have hb := (mul_eq_zero.mp hf.symm).resolve_left
    (mul_ne_zero (mul_ne_zero (by decide) hl) hn)
  have he := (mul_eq_zero.mp hb).resolve_right h3
  have hp : (-4)*t^2 = 0 := by
    calc
      _ = 2*t^2 - 6*t^2 := by ring
      _ = 0 := he
  exact (mul_ne_zero (by decide : (-4 : F) ≠ 0) (pow_ne_zero 2 hn)) hp

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble
