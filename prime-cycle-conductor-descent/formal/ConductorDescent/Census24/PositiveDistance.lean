module

public import ConductorDescent.Census24.PositiveArithmetic

/-!
# Taking absolute values

The offset 32768 is larger than the largest possible signed
sum. Its bit therefore detects the sign. Multiplying by 32767
then selects the low fifteen bits on the appropriate side.
-/

public section

namespace ConductorDescent.Pentagon.Positive

open Finset

open Binary

/-- The sign indicator for a value with offset 32768. -/
def signBit (v : ℕ) := if v < 32768 then 0 else 1

/-- The distance from the offset, before comparing the two sides. -/
@[expose]
def distance (v : ℕ) := if v < 32768 then 32768-v else v-32768

variable {n v : ℕ} {f : ℕ → ℕ}

private theorem sign_and (hv : v < 65536) :
    v &&& 32768 = 32768 * signBit v := by
  change v &&& 2^15 = 2^15 * signBit v
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow]
  by_cases hi : 15 = i
  · subst i
    rw [Nat.testBit_eq_decide_div_mod_eq]
    by_cases h : v < 32768
    · have hs : v / 2^15 = 0 := by omega
      rw [hs, signBit, ite_eq_left h]
      decide
    have hs : v / 2^15 = 1 := by omega
    rw [hs, signBit, ite_eq_right h]
    decide
  rw [decide_eq_false hi, Bool.and_false]
  unfold signBit
  split
  · simp
  rw [mul_one, Nat.testBit_two_pow, decide_eq_false hi]

private theorem field (hv : 0 < v) (hu : v < 65536) :
    v &&& (32767 * signBit v) |||
    ((65536-v) &&& (32767-32767 * signBit v)) = distance v := by
  have h (z : ℕ) : z &&& 32767 = z % 32768 := Nat.and_two_pow_sub_one_eq_mod z 15
  unfold signBit distance
  split
  · rw [mul_zero, tsub_zero, Nat.and_zero, Nat.zero_or, h]
    omega
  rw [mul_one, tsub_self, Nat.and_zero, Nat.or_zero, h]
  omega

theorem distance_le (hv : 0 < v) (hu : v < 65536) : distance v < 32768 := by
  unfold distance
  split <;> omega

theorem distance_int (v : ℕ) : (distance v : ℤ) = |(v : ℤ)-32768| := by
  unfold distance
  rw [abs_eq_max_neg]
  split <;> omega

private theorem spread (hf : ∀ i < n, f i < 65536) :
    ((pack 17 f n &&& (32768*units n)) >>> 15)*32767 =
      pack 17 (fun i => 32767 * signBit (f i)) n := by
  rw [uniform, pack_and (fun i hi => lt_trans (hf i hi) (by decide)) (by intros; decide)]
  have he : pack 17 (fun i => f i &&& 32768) n =
      32768 * pack 17 (fun i => signBit (f i)) n := by
    rw [scale]
    exact pack_congr fun i hi => sign_and (hf i hi)
  rw [he, Nat.shiftRight_eq_div_pow, show (2 : ℕ)^15 = 32768 by decide,
    Nat.mul_div_cancel_left _ (by decide), Nat.mul_comm, scale]

theorem magnitude_eq (hf : ∀ i < 462, 0 < f i ∧ f i < 65536) :
    magnitude (pack 17 f 462) = pack 17 (fun i => distance (f i)) 462 := by
  let g i := 32767 * signBit (f i)
  have hs (i : ℕ) : g i ≤ 32767 := by unfold g signBit; split <;> decide
  have hl (i : ℕ) (hi : i < 462) : f i < 2^17 := lt_trans (hf i hi).2 (by decide)
  have hr (i : ℕ) (_ : i < 462) : g i < 2^17 := (hs i).trans_lt (by decide)
  have hb (i : ℕ) (_ : i < 462) : 65536-f i < 2^17 := by omega
  have hc (i : ℕ) (_ : i < 462) : 32767-g i < 2^17 := by omega
  simp only [magnitude, spread (fun i hi => (hf i hi).2)]
  rw [pack_and hl hr, uniform, uniform, pack_sub (fun i hi => (hf i hi).2.le),
    pack_sub (fun i _ => hs i), pack_and hb hc,
    pack_or (fun i hi => Nat.and_le_left.trans_lt (hl i hi))
      (fun i hi => Nat.and_le_left.trans_lt (hb i hi))]
  exact pack_congr fun i hi => field (hf i hi).1 (hf i hi).2

end ConductorDescent.Pentagon.Positive
