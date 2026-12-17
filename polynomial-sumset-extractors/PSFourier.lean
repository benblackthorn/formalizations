module

public import PSEval
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Basic.Sign.Basic

/-! Joint total variation bounds from the biases of binary parities. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

variable {m n : ℕ}

theorem bitSign_add (a b : F) : bitSign (a + b) = bitSign a * bitSign b := by
  have binary : ∀ t : F, t = 0 ∨ t = 1 := by decide
  rcases binary a with rfl | rfl <;> rcases binary b with rfl | rfl <;>
    simp [bitSign, show (1 : F) + 1 = 0 by decide]

private theorem abs_bitSign (a : F) : |bitSign a| = 1 := by
  unfold bitSign
  split <;> simp

/-- A binary sign has unit norm after extension to the complex numbers. -/
theorem norm_bitSign (a : F) : ‖(bitSign a : ℂ)‖ = 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_bitSign]

/-- Translation by a unit vector cancels the character sum at each nonzero word. -/
theorem character_sum (w : V m) :
    ∑ a : V m, bitSign (a ⬝ᵥ w) = if w = 0 then (2 : ℝ) ^ m else 0 := by
  split
  · subst w
    simp [bitSign]
  · rename_i hw
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
    have flip := Equiv.sum_comp (Equiv.addRight (Pi.single i 1 : V m))
      (fun a : V m => bitSign (a ⬝ᵥ w))
    change w i ≠ 0 at hi
    have hsign : bitSign (w i) = -1 := ite_eq_right hi
    simp only [Equiv.coe_addRight, add_dotProduct, single_dotProduct, one_mul,
      bitSign_add, hsign, mul_neg_one, Finset.sum_neg_distrib] at flip
    exact neg_eq_self.mp flip

private theorem character_product (a w z : V m) :
    bitSign (a ⬝ᵥ w) * bitSign (a ⬝ᵥ z) = bitSign (a ⬝ᵥ (w - z)) := by
  rw [dotProduct_sub, sub_eq_add_neg, bitSign_add]
  simp [bitSign]

private def rowBias (p q : Law n) (out : V n → V n → V m) (x : V n) (a : V m) : ℝ :=
  ∑ y, p.mass x * q.mass y * bitSign (a ⬝ᵥ out x y)

/-- The zero parity accounts for the uniform part of the joint law. -/
private theorem row_inversion (p q : Law n) (out : V n → V n → V m) (x : V n) (z : V m) :
    ∑ a ∈ Finset.univ.erase 0, rowBias p q out x a * bitSign (a ⬝ᵥ z) =
      ((∑ y, if out x y = z then p.mass x * q.mass y else 0) -
        p.mass x / (2 : ℝ) ^ m) * 2 ^ m := by
  have constant : rowBias p q out x 0 * bitSign ((0 : V m) ⬝ᵥ z) = p.mass x := by
    simp [rowBias, bitSign, ← Finset.mul_sum, q.total]
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), constant, sub_mul,
    div_mul_cancel₀ _ (pow_ne_zero _ two_ne_zero)]
  congr 1
  simp only [rowBias, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [mul_assoc, character_product, ← Finset.mul_sum, character_sum, sub_eq_zero]
  split <;> simp [mul_assoc]

private theorem sum_words_const (m : ℕ) (c : ℝ) : (∑ _ : V m, c) = 2 ^ m * c := by
  simp

private theorem row_error (p q : Law n) (out : V n → V n → V m) (x : V n) :
    (∑ z : V m, |(∑ y, if out x y = z then p.mass x * q.mass y else 0) -
      p.mass x / (2 : ℝ) ^ m|) ≤ ∑ a ∈ Finset.univ.erase 0, |rowBias p q out x a| := by
  let B := ∑ a ∈ Finset.univ.erase 0, |rowBias p q out x a|
  have hpos : 0 < (2 : ℝ) ^ m := pow_pos zero_lt_two _
  calc
    _ ≤ ∑ _z : V m, B / (2 : ℝ) ^ m := by
      refine Finset.sum_le_sum fun z _ => (le_div_iff₀ hpos).mpr ?_
      have h := Finset.abs_sum_le_sum_abs
        (fun a => rowBias p q out x a * bitSign (a ⬝ᵥ z)) (Finset.univ.erase 0)
      rw [row_inversion, abs_mul, abs_of_pos hpos] at h
      simpa only [abs_mul, abs_bitSign, mul_one] using h
    _ = B := by
      rw [sum_words_const, mul_div_cancel₀ _ hpos.ne']

private theorem jointTV_of_rowBias {b : ℕ} (p q : Law n) (out : V n → V n → V m)
    (h : ∀ a : V m, a ≠ 0 → (∑ x, |rowBias p q out x a|) ≤ 1 / (2 : ℝ) ^ b) :
    jointTV p q out ≤ ((2 : ℝ) ^ m - 1) / 2 ^ (b + 1) := by
  unfold jointTV
  calc
    _ ≤ (∑ x, ∑ a ∈ Finset.univ.erase 0, |rowBias p q out x a|) / 2 :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => row_error p q out x)
        zero_le_two
    _ ≤ (∑ _a ∈ (Finset.univ : Finset (V m)).erase 0, 1 / (2 : ℝ) ^ b) / 2 := by
      rw [Finset.sum_comm]
      apply div_le_div_of_nonneg_right _ zero_le_two
      exact Finset.sum_le_sum fun a ha => h a (Finset.mem_erase.mp ha).1
    _ = _ := by
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), sum_words_const, ← sub_one_mul,
        ← mul_div_assoc, mul_one, div_div, pow_succ]

/-- A separate weight on the first input selects the sign of its row bias. -/
private theorem sum_abs_rowBias_le (p q : Law n) (out : V n → V n → V m) (a : V m)
    (phase : V n → V n → F) (r s : V n → F)
    (hphase : ∀ x y, a ⬝ᵥ out x y = phase x y + r x + s y)
    {δ : ℝ} (h : ∀ u v : V n → ℂ, (∀ x, ‖u x‖ ≤ 1) → (∀ y, ‖v y‖ ≤ 1) →
      weightedBias p q u v phase ≤ δ) :
    (∑ x, |rowBias p q out x a|) ≤ δ := by
  let u (x : V n) := (SignType.sign (rowBias p q out x a) : ℝ) * bitSign (r x)
  let v (y : V n) := bitSign (s y)
  have hu (x : V n) : ‖(u x : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_bitSign]
    cases SignType.sign (rowBias p q out x a) <;> simp
  have hv (y : V n) : ‖(v y : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (abs_bitSign (s y)).le
  refine le_trans ?_ (h (fun x => u x) (fun y => v y) hu hv)
  simp only [weightedBias, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
    Complex.norm_real, Real.norm_eq_abs]
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) (le_abs_self _)
  intro x _
  rw [← sign_mul_self (rowBias p q out x a), rowBias, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [hphase, bitSign_add, bitSign_add]
  dsimp [u, v, rowBias]
  ac_rfl

/-- Weighted bias bounds for all nonzero parities give the joint error with either
input revealed. The mask need not be symmetric in the two inputs. -/
theorem jointTV_of_parity_bias {D b : ℕ} (hs : EvalSumSmul) (p q : Law n)
    (f : Fin m → Coeff n D) (g : V n → V n → V m)
    (L : Fin m → V n →ₗ[F] V n →ₗ[F] F) (r s : V n → V m)
    (h : ∀ a : V m, a ≠ 0 → ∀ u v : V n → ℂ, (∀ x, ‖u x‖ ≤ 1) → (∀ y, ‖v y‖ ≤ 1) →
      ∀ B : V n →ₗ[F] V n →ₗ[F] F,
        weightedBias p q u v (fun x y =>
          eval (∑ i, a i • f i) (x + y) + (∑ i, a i * g x y i) + B x y) ≤ 1 / (2 : ℝ) ^ b) :
    let out : V n → V n → V m :=
      fun x y i => eval (f i) (x + y) + g x y i + L i x y + r x i + s y i
    jointTV p q out ≤ ((2 : ℝ) ^ m - 1) / 2 ^ (b + 1) ∧
    jointTV q p (fun y x => out x y) ≤ ((2 : ℝ) ^ m - 1) / 2 ^ (b + 1) := by
  intro out
  let B (a : V m) := ∑ i, a i • L i
  let phase (a : V m) (x y : V n) :=
    eval (∑ i, a i • f i) (x + y) + (∑ i, a i * g x y i) + B a x y
  have hphase (a : V m) (x y : V n) :
      a ⬝ᵥ out x y = phase a x y + a ⬝ᵥ r x + a ⬝ᵥ s y := by
    simp only [dotProduct, out, mul_add, Finset.sum_add_distrib, phase, hs Finset.univ a f,
      B, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  constructor
  · apply jointTV_of_rowBias p q
    intro a ha
    exact sum_abs_rowBias_le p q out a (phase a) (fun x => a ⬝ᵥ r x) (fun y => a ⬝ᵥ s y)
      (hphase a) (fun u v hu hv => h a ha u v hu hv (B a))
  · apply jointTV_of_rowBias q p
    intro a ha
    refine sum_abs_rowBias_le q p _ a (fun y x => phase a x y)
      (fun y => a ⬝ᵥ s y) (fun x => a ⬝ᵥ r x) ?_ ?_
    · intro y x
      rw [hphase, add_right_comm]
    · intro u v hu hv
      refine le_trans (le_of_eq ?_) (h a ha v u hv hu (B a))
      change weightedBias q p u v (fun y x => phase a x y) = weightedBias p q v u (phase a)
      unfold weightedBias
      rw [Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      ac_rfl

/-- The cubic bias bound gives joint extraction with either input, with the same constant. -/
theorem strong_of_bias (hb : CubicBias) (hs : EvalSumSmul) : StrongCubicOutput := by
  obtain ⟨C, hC, hbias⟩ := hb
  refine ⟨C, hC, ?_⟩
  intro n k l b h m hn hl hlk hkn hbpos hsize f hf p q hp hq H hH L r s out
  apply jointTV_of_parity_bias (b := b) hs p q f H L r s
  intro a ha u v hu hv B
  exact (hbias n k l b h hn hl hlk hkn hbpos hsize _ (hf a ha) p q hp hq
    u v hu hv _ (hH a ha) B).le

end PolynomialSums
