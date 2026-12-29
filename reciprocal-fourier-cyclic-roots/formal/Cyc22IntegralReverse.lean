module

import Cyc22RestNonsquare
public import Cyc22IntegralOmitted

/-! Leading signed quartics: exact top comparisons using all ten nonzero field points. -/

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble
  renaming tenth_power → tenth

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
namespace IntegralJet

variable {Q : Quad} {f g : Digits}

/-- Monic quartic with lower coefficients in ascending order. -/
@[expose] def quart (a b p h z : F) : F :=
  a + b * z + p * z ^ 2 + h * z ^ 3 + z ^ 4

theorem Frames.zero_pair (r : Frames Q f g) (s : Side) :
    quart (f 0 0) (f 0 1) (f 0 2) (f 0 3) (Q.site s) +
      (sign s : F) * (g 0 0 + g 0 1 * Q.site s) = 0 := by
  have e := r.both 0 (by decide) s
  have he (a : ℕ → F) (n : ℕ) (z : F) : view a (n + 1) z =
      view a n z + a n * z ^ n := Finset.sum_range_succ _ n
  rw [Nat.add_zero, Nat.add_zero, he _ 4, he _ 3, he _ 2, he _ 1, he _ 1] at e
  simp only [view, Finset.sum_range_one, pow_zero, pow_one, mul_one, r.top, one_mul] at e
  exact e

theorem sign_sq (s : Side) : (sign s : F) ^ 2 = 1 := by
  cases s with
  | inl i => change ((1 : ℤ) : F) ^ 2 = 1; decide
  | inr i => change ((-1 : ℤ) : F) ^ 2 = 1; decide

theorem Frames.product {t : F} (r : Frames Q f g) (m : Omitted Q t)
    (z : F) (hz : z ≠ 0) :
    (quart (f 0 0) (f 0 1) (f 0 2) (f 0 3) z ^ 2 -
      (g 0 0 + g 0 1 * z) ^ 2) * ((z - t) ^ 2 - 1) = 0 := by
  rcases m.covered z hz with e | ⟨s, rfl⟩
  · rw [e, sub_self, mul_zero]
  · have he := eq_neg_of_add_eq_zero_left (r.zero_pair s)
    rw [he, neg_sq, mul_pow, sign_sq, one_mul, sub_self, zero_mul]

/-- Equations for the coefficients of the reversed polynomial data. -/
structure ReverseData (t a b p h c : F) : Prop where
  first : 2 * h - 2 * t = 0
  second : h ^ 2 + 2 * p - 2 * t * (2 * h) + (t ^ 2 - 1) = 0
  third : 2 * b + 2 * h * p - 2 * t * (h ^ 2 + 2 * p) + (t ^ 2 - 1) * (2 * h) = 0
  fourth : 2 * a + 2 * h * b + p ^ 2 - 2 * t * (2 * b + 2 * h * p) +
    (t ^ 2 - 1) * (h ^ 2 + 2 * p) = 0
  fifth : 2 * h * a + 2 * p * b - 2 * t * (2 * a + 2 * h * b + p ^ 2) +
    (t ^ 2 - 1) * (2 * b + 2 * h * p) = 0
  sixth : 2 * p * a + b ^ 2 - c ^ 2 - 2 * t * (2 * h * a + 2 * p * b) +
    (t ^ 2 - 1) * (2 * a + 2 * h * b + p ^ 2) = 0

theorem reverse_data {t a b p h l c : F}
    (e : ∀ z : F, z ≠ 0 →
      (quart a b p h z ^ 2 - (l + c * z) ^ 2) * ((z - t) ^ 2 - 1) = 0) :
    ReverseData t a b p h c := by
  let R : Keys := Finset.univ.erase 0
  have hn : 10 ≤ R.card := by
    rw [show R = Finset.univ.erase 0 from rfl,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  let d := t ^ 2 - 1
  let k8 := a ^ 2 - l ^ 2
  let k7 := 2 * a * b - 2 * l * c
  let k6 := 2 * p * a + b ^ 2 - c ^ 2
  let k5 := 2 * h * a + 2 * p * b
  let k4 := 2 * a + 2 * h * b + p ^ 2
  let k3 := 2 * b + 2 * h * p
  let k2 := h ^ 2 + 2 * p
  let k1 := 2 * h
  have eq : ∀ z ∈ R,
      (d * k8 + 1) + (d * k7 - 2 * t * k8) * z +
      (k8 - 2 * t * k7 + d * k6) * z ^ 2 +
      (k7 - 2 * t * k6 + d * k5) * z ^ 3 +
      (k6 - 2 * t * k5 + d * k4) * z ^ 4 +
      (k5 - 2 * t * k4 + d * k3) * z ^ 5 +
      (k4 - 2 * t * k3 + d * k2) * z ^ 6 +
      (k3 - 2 * t * k2 + d * k1) * z ^ 7 +
      (k2 - 2 * t * k1 + d) * z ^ 8 + (k1 - 2 * t) * z ^ 9 = 0 := by
    intro z hz
    have he := e z (Finset.mem_erase.mp hz).1
    rw [quart] at he
    dsimp only [d, k8, k7, k6, k5, k4, k3, k2, k1]
    linear_combination he - tenth (Finset.mem_erase.mp hz).1
  obtain ⟨_, _, _, _, h6, h5, h4, h3, h2, h1⟩ := test10 hn eq
  exact ⟨h1, h2, h3, h4, h5, h6⟩

end IntegralJet
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
