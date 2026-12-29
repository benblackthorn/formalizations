module

public import Cyc22RestTransfer

/-! Each repeated signed column annihilates the same physical minority signal. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

variable {X Y C D : Keys} {A B : Signal} {q : C22ProjectiveRoot}
variable {a c e i j k x y z : F} {L M N : ℂ}

theorem both_zero (p : Unequal X Y C D) (w : ChannelsAt q X Y C D A B)
    {r : F} (hr : r ∈ D) : ft q B r = 0 := by
  have hu := w.plus r (p.both hr)
  have hv := w.minus r hr
  have he : 2 * ft q B r = ft q (A+B) r - ft q (A-B) r := by
    simp only [ft_wave, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro v _
    rw [Pi.add_apply, Pi.sub_apply]
    ring
  rw [hu, hv, sub_zero] at he
  exact (mul_eq_zero.mp he).resolve_left (by norm_num)

theorem minority (p : Unequal X Y C D) (w : ChannelsAt q X Y C D A B)
    {r : F} (hr : r ∈ Y) : (A+B) r = B r := by
  have h : A r = 0 := by
    by_contra hn
    exact Finset.disjoint_left.mp p.apart (w.left r hn) hr
  rw [Pi.add_apply, h, zero_add]

theorem actual_zero (p : Unequal X Y C D) (w : ChannelsAt q X Y C D A B)
    (hY : Y = {c+x,c+y,c+z}) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hN : N ≠ 0) (hL : minor q a i j * L = N * minor q a j k)
    (hM : minor q a i j * M = N * minor q a k i)
    (hf : ∀ v, raySum q i j k L M N v = centeredSignal q (A+B) c e v)
    {t : F} (ht : e+t ∈ D) : combine (capWave q) a i j k x y z t = 0 := by
  have hs : Within {c+x,c+y,c+z} B := hY ▸ w.right
  have he := supported_three hs (by simpa using hxy) (by simpa using hxz)
    (by simpa using hyz) (fun r => capWave q ((e+t)*r))
  have hb := both_zero p w ht
  rw [ft_wave, he] at hb
  have h1 := minority p w (show c+x ∈ Y by rw [hY]; simp)
  have h2 := minority p w (show c+y ∈ Y by rw [hY]; simp)
  have h3 := minority p w (show c+z ∈ Y by rw [hY]; simp)
  apply mul_left_cancel₀ hN
  calc
    N * combine (capWave q) a i j k x y z t =
        (11 * minor q a i j * capWave q (-((e+t)*c))) *
          (B (c+x) * capWave q ((e+t)*(c+x)) +
            (B (c+y) * capWave q ((e+t)*(c+y)) + B (c+z) * capWave q ((e+t)*(c+z)))) := by
      unfold combine
      rw [mul_add, mul_add, phase_transfer hL hM hf, phase_transfer hL hM hf,
        phase_transfer hL hM hf, h1, h2, h3]
      ring
    _ = N * 0 := by rw [hb, mul_zero, mul_zero]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble
