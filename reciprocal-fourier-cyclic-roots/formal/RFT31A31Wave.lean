module

public import RFT31A31Original
public import Mathlib.Algebra.BigOperators.Ring.Finset

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot

open CyclotomicBank

/-- Generating polynomial of a literal word at a frequency point. -/
@[expose] def wave (r : Literal) (q z w : ℂ) : ℂ :=
  ∑ i : Label, w ^ i.val * letter r q z i

/-- The denominator letters are reciprocals. The second z is z⁻¹, not star z. -/
theorem positive_product (r : Literal) (q ω z : ℂ) (k : Label) :
    lagAt r q ω z k =
      wave r q z (ω ^ k.val) * wave r q⁻¹ z⁻¹ ((ω ^ k.val)⁻¹) := by
  unfold lagAt wave
  rw [Fintype.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [letter, div_eq_mul_inv, mul_inv_rev, inv_pow, inv_zpow, pow_mul]
  ring

private theorem half_turn {n : ℕ} {x : ℂ} (hx : IsPrimitiveRoot x (2*n))
    (hn : 0 < n) : x ^ n = -1 := by
  have e : x^n * x^n = 1 := by
    rw [← pow_add, ← two_mul]
    exact hx.pow_eq_one
  have h : x^n ≠ 1 := by
    intro hz
    have hl := Nat.le_of_dvd hn (hx.dvd_of_pow_eq_one n hz)
    omega
  have f : (x^n - 1) * (x^n + 1) = 0 := by linear_combination e
  have g := (mul_eq_zero.mp f).resolve_left (sub_ne_zero.mpr h)
  calc
    x^n = (x^n + 1) - 1 := by ring
    _ = -1 := by simp only [g, zero_sub]

theorem colour_six {q : ℂ} (hq : IsPrimitiveRoot q 12) : q ^ 6 = -1 :=
  half_turn (n := 6) hq (by norm_num)

theorem fourier_square {ω : ℂ} (hω : IsPrimitiveRoot ω 26) :
    IsPrimitiveRoot (ω ^ 2) 13 := by
  constructor
  · rw [← pow_mul]
    exact hω.pow_eq_one
  · intro m e
    rw [← pow_mul] at e
    obtain ⟨b,hb⟩ := hω.dvd_of_pow_eq_one (2*m) e
    exact ⟨b, by omega⟩

/-- Positive or negative power of the chosen root indexed by a slot. -/
@[expose] def node (y : ℂ) (a : Slot) (l : Bool) : ℂ :=
  if l then -(y ^ a.val) else y ^ a.val

theorem frequency_power {ω : ℂ} (hω : IsPrimitiveRoot ω 26)
    (a : Slot) (l : Bool) :
    ω ^ (frequency (a,l)).val = node (ω ^ 2) a l := by
  have turn (m : ℕ) : ω ^ (m % 26) = ω ^ m := by
    calc
      _ = ω ^ (m % 26) * (ω ^ 26) ^ (m / 26) := by simp [hω.pow_eq_one]
      _ = _ := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]
  change ω ^ ((2*a.val + (if l then 13 else 0)) % 26) = _
  rw [turn, pow_add, pow_mul]
  cases l <;> simp [node, half_turn (n := 13) hω (by norm_num)]

end RFT31.OriginalSix.Pilot
