module

public import ConductorDescent.NineMotion.Middle.Keys
public import ConductorDescent.NineMotion.Middle.Population

/-!
# Size of the integer tests

Even the unused base-four digits satisfy these bounds, so testing
a complete page needs no prior assumption about valid words.
All the sums below fit in signed fields of 32 bits.
-/

public section

namespace ConductorDescent.NineMotion.Middle

open Finset Pentagon.Binary

variable {t i j u : ℕ}

theorem slope_range (t i : ℕ) : -1 ≤ slope t i ∧ slope t i ≤ 2 := by
  rw [slope]
  have := piece_lt t (2*place i) 2
  omega

theorem slope_abs (t i : ℕ) : |slope t i| ≤ 2 := by
  have := slope_range t i
  rw [abs_le]
  omega

theorem full14 {f : ℕ → ℤ} {a b : ℤ} (h : ∀ i < 14, a ≤ f i ∧ f i ≤ b) :
    14*a ≤ ∑ i ∈ range 14, f i ∧ ∑ i ∈ range 14, f i ≤ 14*b := by
  have hl := sum_le_sum (s := range 14) fun i hi => (h i (mem_range.mp hi)).1
  have hr := sum_le_sum (s := range 14) fun i hi => (h i (mem_range.mp hi)).2
  simpa only [sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat] using And.intro hl hr

private theorem signed_cost (t : ℕ) (hj : j < 14) :
    -114688 ≤ ∑ i ∈ range 14, slope t i * alt (lag j) i ∧
    ∑ i ∈ range 14, slope t i * alt (lag j) i ≤ 114688 := by
  have ha : ∀ x y : Fin 14, |alt (lag x) y| ≤ 4096 := by decide +kernel
  refine full14 (a := -8192) (b := 8192) fun i hi => ?_
  have hh := mul_le_mul (slope_abs t i) (ha ⟨j,hj⟩ ⟨i,hi⟩) (abs_nonneg _) (by decide)
  rw [← abs_mul,abs_le] at hh
  exact hh

theorem due_range (t : ℕ) (hj : j < 14) : 0 ≤ due t j ∧ due t j ≤ 114688 :=
  ⟨abs_nonneg _, abs_le.mpr (signed_cost t hj)⟩

theorem sum_range_due (t : ℕ) : 0 ≤ sumDue t ∧ sumDue t ≤ 1605632 :=
  full14 (a := 0) (b := 114688) (fun _ => due_range t)

theorem tag_range (t : ℕ) (hi : i < 14) : 0 ≤ tagDue t i ∧ tagDue t i ≤ 822083584 := by
  have ha : ∀ x y : Fin 14, 0 ≤ multiplier x y ∧ multiplier x y ≤ 512 := by decide +kernel
  refine full14 (a := 0) (b := 58720256) fun j hj => ?_
  have hh := ha ⟨i,hi⟩ ⟨j,hj⟩
  have hd := due_range t hj
  exact ⟨mul_nonneg hh.1 hd.1,mul_le_mul hh.2 hd.2 hd.1 (by decide)⟩

namespace Lanes

theorem wide {w : ℕ} (hw : 32 ≤ w) : (2147483648 : ℤ) ≤ 2^(w-1) :=
  pow_le_pow_right₀ (show (1:ℤ) ≤ 2 by decide) (show 31 ≤ w-1 by omega)

theorem check_bit {n w i : ℕ} {f : ℕ → ℤ} (hw : 0 < w) (hf : room n w f) (hi : i < n) :
    (signs n w (word n w f)).testBit (i*w) = true ↔ 0 ≤ f i := by
  rw [signs,Nat.testBit_and,one hw hi,Bool.and_true,sign_bit hw hf hi,decide_eq_true_eq]

end Lanes

end ConductorDescent.NineMotion.Middle
