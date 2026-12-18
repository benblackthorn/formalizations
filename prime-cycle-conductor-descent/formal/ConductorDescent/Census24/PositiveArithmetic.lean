module

public import ConductorDescent.Census24.PositiveCodec

/-!
# Arithmetic in the seventeen-bit fields

An addition or multiplication is an identity of integers until
we read a field. At that point we need bounds on the resulting
coefficients. For subtraction we first prove nonnegativity in
each field.
-/

public section

namespace ConductorDescent.Pentagon.Positive

open Finset

open Binary

variable {n : ℕ} {f g : ℕ → ℕ}

theorem pack_add (n : ℕ) (f g : ℕ → ℕ) :
    pack 17 f n + pack 17 g n = pack 17 (fun i => f i + g i) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pack, pack, pack, ← ih]
    ring

theorem scale (a n : ℕ) (f : ℕ → ℕ) :
    a * pack 17 f n = pack 17 (fun i => a * f i) n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack, pack, ← ih]
    ring

theorem uniform (a n : ℕ) : a * units n = pack 17 (fun _ => a) n := by
  rw [units_eq, scale]
  simp only [mul_one]

theorem pack_sub (h : ∀ i < n, g i ≤ f i) :
    pack 17 f n - pack 17 g n = pack 17 (fun i => f i - g i) n := by
  refine Nat.sub_eq_of_eq_add ?_
  rw [pack_add]
  exact pack_congr fun i hi => (Nat.sub_add_cancel (h i hi)).symm

theorem pack_sum {α : Type} (s : Finset α) (f : α → ℕ → ℕ) (n : ℕ) :
    ∑ a ∈ s, pack 17 (f a) n = pack 17 (fun i => ∑ a ∈ s, f a i) n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    simp only [pack, sum_add_distrib, ← mul_sum, ih]

theorem pack_and (hf : ∀ i < n, f i < 2^17) (hg : ∀ i < n, g i < 2^17) :
    pack 17 f n &&& pack 17 g n = pack 17 (fun i => f i &&& g i) n := by
  have hw : 0 < 17 := by decide
  have hfg (i : ℕ) (hi : i < n) : f i &&& g i < 2^17 := Nat.and_le_left.trans_lt (hf i hi)
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < n*17
  · rw [test_pack hw hf hi, test_pack hw hg hi, test_pack hw hfg hi, Nat.testBit_and]
  have hl := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt hi)
  rw [Nat.testBit_lt_two_pow ((pack_lt hw hf).trans_le hl), Bool.false_and,
    Nat.testBit_lt_two_pow ((pack_lt hw hfg).trans_le hl)]

theorem pack_or (hf : ∀ i < n, f i < 2^17) (hg : ∀ i < n, g i < 2^17) :
    pack 17 f n ||| pack 17 g n = pack 17 (fun i => f i ||| g i) n := by
  have hw : 0 < 17 := by decide
  have hfg (i : ℕ) (hi : i < n) : f i ||| g i < 2^17 := Nat.or_lt_two_pow (hf i hi) (hg i hi)
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  by_cases hi : i < n*17
  · rw [test_pack hw hf hi, test_pack hw hg hi, test_pack hw hfg hi, Nat.testBit_or]
  have hl := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt hi)
  rw [Nat.testBit_lt_two_pow ((pack_lt hw hf).trans_le hl),
    Nat.testBit_lt_two_pow ((pack_lt hw hg).trans_le hl),
    Nat.testBit_lt_two_pow ((pack_lt hw hfg).trans_le hl), Bool.or_false]

end ConductorDescent.Pentagon.Positive
