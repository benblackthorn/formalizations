module

public import ConductorDescent.Census24.PositiveScore
import ConductorDescent.Census24.PositiveRepeat

/-!
# The threshold bit

Each magnitude is below 32768. Including the fixed offset,
their sum fits in seventeen bits. The top bit is zero when
the absolute values sum to at most 11384.
-/

public section

namespace ConductorDescent.Pentagon.Positive

open Finset

open Binary

variable {a b x : ℕ}

private theorem top {f : ℕ → ℕ} {n i : ℕ} (hf : ∀ j < n, f j < 2^17)
    (hi : i < n) (hv : f i < 65536) :
    (pack 17 f n).testBit (17*i+16) = false := by
  rw [test_pack (by decide) hf (by omega),
    show (17*i+16)/17 = i by omega, show (17*i+16)%17 = 16 by omega]
  exact Nat.testBit_lt_two_pow hv

private theorem comparison {f g : ℕ → ℕ}
    (hf : ∀ i, f i < 32768) (hg : ∀ i, g i < 32768)
    (ha : a < 462) (hb : b < 462) (hv : f a + g b ≤ 11384) :
    (tile (17*462) (pack 17 f 462) 9 463 +
      tile (17*463) (pack 17 g 462) 9 462 + 54151*units 213906).testBit
        (17*address a b+16) = false := by
  have hp (i : ℕ) : pad g i < 32768 := by
    unfold pad
    split
    · exact hg i
    decide
  rw [pad_pack g, repeat_pack (by decide) (by decide)
      (fun i _ => (hf i).trans (by decide)),
    repeat_pack (by decide) (by decide) (fun i _ => (hp i).trans (by decide))]
  rw [show 463*462 = 213906 by decide]
  rw [pack_add, uniform, pack_add]
  refine top ?_ (address_lt ha) ?_
  · intro i hi
    have := hf (i%462)
    have := hp (i%463)
    omega
  rw [address_left a b ha, address_right a b (by omega), pad, ite_eq_left hb]
  omega

theorem passes (hg : Parity.Good (Parity.read x)) (z : ℕ × ℕ)
    (ha : a < 462) (hb : b < 462)
    (hv : |score (sequence (letters x 0) real z) a| +
      |score (sequence (letters x 1) imag z) b| ≤ 11384) :
    (fails (letters x 0) (letters x 1) (weights real z,weights imag z)).testBit
      (17*address a b+16) = false := by
  let f := sequence (letters x 0) real z
  let g := sequence (letters x 1) imag z
  have hf (i : ℕ) : f i ≤ 3220 := entry_le real_small z _
  have hi (i : ℕ) : g i ≤ 3220 := entry_le imag_small z _
  have hl (i : ℕ) := shifted_bound hf i
  have hr (i : ℕ) := shifted_bound hi i
  simp only [fails, signed_eq real_small z hg (by decide : 0 < 2),
    signed_eq imag_small z hg (by decide : 1 < 2), Nat.testBit_and]
  rw [magnitude_eq (fun i _ => hl i), magnitude_eq (fun i _ => hr i)]
  rw [comparison (fun i => distance_le (hl i).1 (hl i).2)
    (fun i => distance_le (hr i).1 (hr i).2) ha hb ?_, Bool.false_and]
  change |score f a| + |score g b| ≤ 11384 at hv
  rw [← score_value hf, ← score_value hi] at hv
  omega

end ConductorDescent.Pentagon.Positive
