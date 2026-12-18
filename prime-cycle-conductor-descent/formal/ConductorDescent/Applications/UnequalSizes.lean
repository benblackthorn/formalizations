module

public import ConductorDescent.Applications.UnequalShape

/-!
# Reading the two cardinalities

Check the negative support size first. The three possible
differences of cardinalities determine the positive size.
-/

public section

namespace ConductorDescent.Unequal

open Motion DigitCheck

open Triples

variable {p : ℕ} {l s : ℕ → ℕ}

theorem sizes_bit (hp : p < OddCatalog.width) :
    (sizes (OddCatalog.walk 30 l (fun _ => 1) 29)
      (OddCatalog.walk 30 s (fun _ => 1) 29)).testBit p = true ↔
    Fits (read l p).card (read s p).card := by
  rw [sizes, Plane.anyBit_iff]
  constructor
  · rintro ⟨j, hj, he⟩
    rw [Nat.testBit_and, Bool.and_eq_true, bit_size hp (by omega),
      Nat.testBit_or, Bool.or_eq_true, Nat.testBit_or, Bool.or_eq_true,
      bit_size hp (by omega), bit_size hp (by omega)] at he
    unfold Fits
    obtain ⟨ha, hb⟩ := he
    rcases hb with (hb | hb) | hb
    · by_cases hn : j = 0
      · rw [ite_eq_left hn, Nat.zero_testBit] at hb
        contradiction
      rw [ite_eq_right hn, bit_size hp (by omega)] at hb
      omega
    · omega
    omega
  intro h
  unfold Fits at h
  refine ⟨(read s p).card, by omega, ?_⟩
  rw [Nat.testBit_and, Bool.and_eq_true, bit_size hp (by omega),
    Nat.testBit_or, Bool.or_eq_true, Nat.testBit_or, Bool.or_eq_true,
    bit_size hp (by omega), bit_size hp (by omega)]
  refine ⟨rfl, ?_⟩
  rcases h.2.2 with he | he | he
  · left
    left
    rw [ite_eq_right (by omega), bit_size hp (by omega)]
    exact he
  · exact .inl (.inr he)
  exact .inr he

end ConductorDescent.Unequal
