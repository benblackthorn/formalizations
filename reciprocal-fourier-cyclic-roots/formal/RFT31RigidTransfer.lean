module

public import RFT31RigidStatement
public import Mathlib.RingTheory.RootsOfUnity.Minpoly
import Mathlib.Data.Nat.GCD.Basic

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.RigidTrace

open Polynomial

/-- The two evaluations come from one integer polynomial. -/
abbrev Carries (x y a b : ℂ) : Prop :=
  ∃ P : Polynomial ℤ, aeval x P = a ∧ aeval y P = b

namespace Carries

variable {x y a b c d : ℂ}

theorem generator (x y : ℂ) : Carries x y x y :=
  ⟨X, aeval_X x, aeval_X y⟩

theorem integer (x y : ℂ) (z : ℤ) : Carries x y z z := by
  refine ⟨(z : Polynomial ℤ), ?_, ?_⟩ <;> rw [map_intCast]

theorem mul (h : Carries x y a b) (j : Carries x y c d) :
    Carries x y (a * c) (b * d) := by
  obtain ⟨P, hp, hp'⟩ := h
  obtain ⟨Q, hq, hq'⟩ := j
  refine ⟨P * Q, ?_, ?_⟩
  · rw [map_mul, hp, hq]
  · rw [map_mul, hp', hq']

theorem sub (h : Carries x y a b) (j : Carries x y c d) :
    Carries x y (a - c) (b - d) := by
  obtain ⟨P, hp, hp'⟩ := h
  obtain ⟨Q, hq, hq'⟩ := j
  refine ⟨P - Q, ?_, ?_⟩
  · rw [map_sub, hp, hq]
  · rw [map_sub, hp', hq']

theorem pow (h : Carries x y a b) (n : ℕ) : Carries x y (a ^ n) (b ^ n) := by
  obtain ⟨P, hp, hp'⟩ := h
  refine ⟨P ^ n, ?_, ?_⟩
  · rw [map_pow, hp]
  · rw [map_pow, hp']

theorem sum {ι : Type} (s : Finset ι) {f g : ι → ℂ}
    (h : ∀ i, Carries x y (f i) (g i)) :
    Carries x y (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  let P (i : ι) : Polynomial ℤ := Classical.choose (h i)
  have he (i : ι) : aeval x (P i) = f i ∧ aeval y (P i) = g i :=
    Classical.choose_spec (h i)
  refine ⟨∑ i ∈ s, P i, ?_, ?_⟩
  · rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => (he i).1
  · rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => (he i).2

theorem zero_transfer {n m : ℕ} (hn : 0 < n) (hx : x ^ n = 1)
    (hm : m.Coprime n) (h : Carries x (x ^ m) a b) (ha : a = 0) : b = 0 := by
  have hdiv : orderOf x ∣ n := orderOf_dvd_of_pow_eq_one hx
  have hc : m.Coprime (orderOf x) := hm.of_dvd_right hdiv
  have hprim := IsPrimitiveRoot.orderOf x
  have hpos : 0 < orderOf x := Nat.pos_of_dvd_of_pos hdiv hn
  obtain ⟨P, hP, hQ⟩ := h
  have hd : minpoly ℤ x ∣ P :=
    minpoly.isIntegrallyClosed_dvd (hprim.isIntegral hpos) (hP.trans ha)
  obtain ⟨Q, hq⟩ := hd
  rw [← hQ, hq, map_mul, hprim.minpoly_eq_pow_coprime hc, minpoly.aeval, zero_mul]

theorem rational {n m : ℕ} (hn : 0 < n) (hx : x ^ n = 1)
    (hm : m.Coprime n) (h : Carries x (x ^ m) a b)
    (q : ℚ) (ha : a = (q : ℂ)) : b = (q : ℂ) := by
  have hd : (q.den : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hq : (q : ℂ) * (q.den : ℂ) = q.num := by
    rw [Rat.cast_def, div_mul_cancel₀ _ hd]
  have hden : Carries x (x ^ m) (q.den : ℂ) (q.den : ℂ) := by
    simpa only [Int.cast_natCast] using integer x (x ^ m) (q.den : ℤ)
  apply mul_right_cancel₀ hd
  rw [hq]
  exact sub_eq_zero.mp (zero_transfer hn hx hm ((h.mul hden).sub
    (integer x (x ^ m) q.num)) (by rw [ha, hq, sub_self]))

end Carries

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.RigidTrace
