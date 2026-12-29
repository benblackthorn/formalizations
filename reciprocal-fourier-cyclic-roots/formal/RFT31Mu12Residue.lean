module

public import RFT31P17Statement
public import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.CharP.Lemmas

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.Mu12Residue

variable {K : Type*} [CommRing K]

/-- Sum of the even or odd lag coefficients according to the flag. -/
abbrev bin (a : Time → K) (even : Bool) : K :=
  ∑ h : Time, if even then (if h.val % 2 = 0 then a h else 0)
    else (if h.val % 2 = 0 then 0 else a h)

/-- Bilinear sum of lag coefficients against character values. -/
abbrev weighted (a χ : Time → K) : K := ∑ h : Time, a h * χ h

/-- The two actual lag-parity bins may vanish separately, not just in total. -/
theorem weighted_eq_bins (a χ : Time → K) (E O : K)
    (he : ∀ h, h.val % 2 = 0 → χ h = E)
    (ho : ∀ h, h.val % 2 ≠ 0 → χ h = O) :
    weighted a χ = bin a true * E + bin a false * O := by
  classical
  calc
    _ = ∑ h : Time,
        ((if h.val % 2 = 0 then a h else 0) * E +
         (if h.val % 2 = 0 then 0 else a h) * O) := by
      refine Finset.sum_congr rfl ?_
      intro h _
      by_cases q : h.val % 2 = 0
      · simp [q, he h q]
      · simp [q, ho h q]
    _ = _ := by
      simp [bin, Finset.sum_add_distrib, Finset.sum_mul]

/-- Characteristic 13 endpoint after the residue character has become parity-constant. -/
theorem correction_char13 (a b χ : Time → K) (E O s t : K)
    (he : ∀ h, h.val % 2 = 0 → χ h = E)
    (ho : ∀ h, h.val % 2 ≠ 0 → χ h = O)
    (aE : bin a true = 0) (aO : bin a false = 0)
    (bE : bin b true = 0) (bO : bin b false = 0) :
    weighted a χ * s + weighted b χ * t = 0 := by
  rw [weighted_eq_bins a χ E O he ho, weighted_eq_bins b χ E O he ho,
    aE, aO, bE, bO]
  ring

/-- Adding 13 is the bijection between the odd and even supports. -/
theorem weighted_half_shift (a χ : Time → K) (hc : ∀ h, χ (h + 13) = χ h) :
    weighted (fun h => a (h + 13)) χ = weighted a χ := by
  change (∑ h : Time, a (h + 13) * χ h) = ∑ h : Time, a h * χ h
  refine Fintype.sum_equiv (Equiv.addLeft (13 : Time)) _ _ ?_
  intro h
  change a (h + 13) * χ h = a (13 + h) * χ (13 + h)
  rw [add_comm (13 : Time) h, hc h]

private theorem square_sub_one_char2 [CharP K 2] (x : K) :
    (x - 1) ^ 2 = x ^ 2 - 1 := by
  have htwo : (2 : K) = 0 := CharP.cast_eq_zero K 2
  calc
    _ = x ^ 2 - 1 + (2 : K) * (1 - x) := by ring
    _ = _ := by rw [htwo, zero_mul, add_zero]

private theorem eq_one_of_square_char2 [IsDomain K] [CharP K 2] {x : K}
    (hx : x ^ 2 = 1) : x = 1 := by
  have hz : (x - 1) ^ 2 = 0 := by rw [square_sub_one_char2, hx, sub_self]
  rw [pow_two] at hz
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).elim id id)

theorem cube_of_twelfth_char2 [IsDomain K] [CharP K 2] {t : K}
    (ht : t ^ 12 = 1) : t ^ 3 = 1 := by
  have h4 : ((t ^ 3) ^ 2) ^ 2 = 1 := by
    rw [← pow_mul, ← pow_mul]
    exact ht
  exact eq_one_of_square_char2 (eq_one_of_square_char2 h4)

theorem half_of_order26_char2 [IsDomain K] [CharP K 2] {q : K}
    (hq : q ^ 26 = 1) : q ^ 13 = 1 := by
  apply eq_one_of_square_char2
  rw [← pow_mul]
  exact hq

/-- Characteristic two in an integral domain; all terms are polynomial. -/
theorem correction_char2 [IsDomain K] [CharP K 2] (a b χ : Time → K) {t : K}
    (hc : ∀ h, χ (h + 13) = χ h)
    (hab : b = a ∨ b = fun h => a (h + 13))
    (ht : t ^ 12 = 1) :
    weighted a χ * (t - t ^ 11) + weighted b χ * (t ^ 2 - t ^ 10) = 0 := by
  have h3 := cube_of_twelfth_char2 ht
  have h11 : t ^ 11 = t ^ 2 := by
    change t ^ (3 * 3 + 2) = t ^ 2
    rw [pow_add, pow_mul, h3, one_pow, one_mul]
  have h10 : t ^ 10 = t := by
    change t ^ (3 * 3 + 1) = t
    rw [pow_add, pow_mul, h3, one_pow, one_mul, pow_one]
  have hw : weighted b χ = weighted a χ := by
    rcases hab with h | h
    · rw [h]
    · rw [h, weighted_half_shift a χ hc]
  rw [hw, h11, h10]
  ring

/-- Positive-sign character on the original order-26 addresses. -/
@[expose] def character (q : K) (k h : Time) : K := (q ^ k.val) ^ h.val

private theorem power_add_address {x : K} (hx : x ^ 26 = 1) (i j : Time) :
    x ^ (i + j).val = x ^ i.val * x ^ j.val := by
  have reduce (n : ℕ) : x ^ (n % 26) = x ^ n := by
    calc
      _ = x ^ (n % 26 + 26 * (n / 26)) := by rw [pow_add, pow_mul, hx, one_pow, mul_one]
      _ = _ := by rw [Nat.mod_add_div]
  rw [ZMod.val_add, reduce, pow_add]

private theorem character_base26 {q : K} (hq : q ^ 26 = 1) (k : Time) :
    (q ^ k.val) ^ 26 = 1 := by
  rw [← pow_mul, Nat.mul_comm k.val 26, pow_mul, hq, one_pow]

theorem character_half_period [IsDomain K] [CharP K 2] {q : K}
    (hq : q ^ 26 = 1) (k h : Time) : character q k (h + 13) = character q k h := by
  have hp := half_of_order26_char2 (character_base26 hq k)
  change (q ^ k.val) ^ (h + 13).val = (q ^ k.val) ^ h.val
  rw [power_add_address (character_base26 hq k) h 13]
  change (q ^ k.val) ^ h.val * (q ^ k.val) ^ 13 = _
  rw [hp, mul_one]

theorem square_of_order26_char13 [IsDomain K] [CharP K 13] {q : K}
    (hq : q ^ 26 = 1) : q ^ 2 = 1 := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  have h : (q ^ 2 - 1) ^ 13 = 0 := by
    rw [sub_pow_char (p := 13), ← pow_mul, one_pow]
    change q ^ 26 - 1 = 0
    rw [hq, sub_self]
  by_contra hn
  exact (pow_ne_zero 13 (sub_ne_zero.mpr hn)) h

theorem character_parity_char13 [IsDomain K] [CharP K 13] {q : K}
    (hq : q ^ 26 = 1) (k h : Time) :
    character q k h = if h.val % 2 = 0 then 1 else q ^ k.val := by
  have hs := square_of_order26_char13 (character_base26 hq k)
  have hv : h.val = h.val % 2 + 2 * (h.val / 2) := (Nat.mod_add_div _ _).symm
  calc
    _ = (q ^ k.val) ^ (h.val % 2) := by
      unfold character
      conv_lhs => rw [hv, pow_add, pow_mul, hs, one_pow, mul_one]
    _ = _ := by
      by_cases he : h.val % 2 = 0
      · simp [he]
      · have ho : h.val % 2 = 1 := by omega
        rw [ho, pow_one, ite_eq_right (by decide : (1 : Nat) ≠ 0)]

/-- Summing every original address gives zero in either residual characteristic. -/
theorem character_sum_zero [IsDomain K] {q : K} (hq : q ^ 26 = 1)
    (h26 : (26 : K) = 0) (k : Time) : (∑ h : Time, character q k h) = 0 := by
  let x := q ^ k.val
  have hx26 : x ^ 26 = 1 := character_base26 hq k
  change (∑ h : Time, x ^ h.val) = 0
  by_cases hx : x = 1
  · simpa [hx, ZMod.card] using h26
  · have hs : (∑ h : Time, x ^ h.val) * x = ∑ h : Time, x ^ h.val := by
      rw [Finset.sum_mul]
      refine Fintype.sum_equiv (Equiv.addRight (1 : Time)) _ _ ?_
      intro h
      change x ^ h.val * x = x ^ (h + 1).val
      rw [power_add_address hx26 h 1]
      change x ^ h.val * x = x ^ h.val * x ^ 1
      rw [pow_one]
    have hz : (∑ h : Time, x ^ h.val) * (x - 1) = 0 := by
      rw [mul_sub, hs, mul_one, sub_self]
    exact (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hx)

/-- The literal background, 26 at lag zero and -1 elsewhere, contributes 1. -/
theorem baseline_one [IsDomain K] {q : K} (hq : q ^ 26 = 1)
    (h26 : (26 : K) = 0) (k : Time) :
    weighted (fun h => if h = 0 then 26 else -1) (character q k) = 1 := by
  classical
  calc
    _ = ∑ h : Time, ((if h = 0 then character q k h else 0) - character q k h) := by
      refine Finset.sum_congr rfl ?_
      intro h _
      by_cases he : h = 0 <;> simp [he, h26]
    _ = _ := by
      rw [Finset.sum_sub_distrib, character_sum_zero hq h26 k]
      simp [character]

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.Mu12Residue
end
