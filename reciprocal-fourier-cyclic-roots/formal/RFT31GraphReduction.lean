module

public import RFT31GraphFourier
public import Mathlib.Algebra.CharP.Basic

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus

variable {n : ℕ} [NeZero n] {ω : ℂ}

theorem prime_power_inj {R : Type*} [CommRing R] [IsDomain R] {q : ℕ}
    [CharP R q] (hq : q.Prime) (a : ℕ) {x y : R}
    (he : x ^ (q ^ a) = y ^ (q ^ a)) : x = y := by
  let : Fact q.Prime := ⟨hq⟩
  have hz : (x - y) ^ (q ^ a) = 0 := by
    change iterateFrobenius R q a (x - y) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr he
  exact sub_eq_zero.mp ((pow_eq_zero_iff (pow_ne_zero a hq.ne_zero)).mp hz)

omit [NeZero n] in
theorem reduced_label {R : Type*} [CommRing R] [IsDomain R] {q a m : ℕ} [CharP R q]
    (hq : q.Prime) (hn : n = q ^ a * m) {z : R} (hz : z ^ n = 1)
    {k l : ZMod n} (he : k.val % m = l.val % m) : z ^ k.val = z ^ l.val := by
  have hp : (z ^ (q ^ a)) ^ m = 1 := by rw [← pow_mul, ← hn, hz]
  apply prime_power_inj hq a
  rw [pow_flip z k.val, pow_flip z l.val, ← periodic hp k.val, he, periodic hp]

theorem reduced_transform {K : Subfield ℂ} (P : Ideal (integers K))
    (hp : P.IsPrime) {q a m : ℕ} (hq : q.Prime) (hn : n = q ^ a * m)
    (hP : (q : integers K) ∈ P) {k l : ZMod n} (he : k.val % m = l.val % m)
    (z : integers K) (hz : z ^ n = 1) (f : ZMod n → integers K) :
    Ideal.Quotient.mk P (∑ j : ZMod n, (z ^ k.val) ^ j.val * f j) =
    Ideal.Quotient.mk P (∑ j : ZMod n, (z ^ l.val) ^ j.val * f j) := by
  let : P.IsPrime := hp
  let : CharP (↥(integers K) ⧸ P) q :=
    (CharP.charP_iff_prime_eq_zero hq).mpr (by
      simpa only [map_natCast] using (Ideal.Quotient.eq_zero_iff_mem (I := P)).mpr hP)
  have hu : (Ideal.Quotient.mk P z) ^ n = 1 := by rw [← map_pow, hz, map_one]
  have hw := reduced_label hq hn hu he
  simp only [map_sum, map_mul, map_pow, hw]

end Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus
