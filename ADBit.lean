module

public import ApproximateDuality
import ADBlocks
import ADSharp
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # One bit needs logarithmically many repetitions

Main §1, after Theorem 1.5 (claim `one-bit`). Take `k = 1` and `X₁` Bernoulli of parameter
`1/(2s)` on `ZMod 2`, for real `s ≥ 2`. Then `M_s = 1`, since
`(1 - 1/s + 1/(2s²))^s ≤ e^{-3/4} < 1/2`. The sum of `t` draws has bias `(1 - 1/s)^t`, so its
most likely value is zero, with probability exactly `(1 + (1 - 1/s)^t)/2`, and its min-entropy
deficit is `log(1 + (1 - 1/s)^t)`. Since `-log(1 - 1/s)` lies between `1/s` and `2/s`, reaching
min-entropy `(1 - ε) M_s` needs `t ≥ s log(1/ε) / 2` repetitions. This holds for every
`ε > 0`, so `Ω(s log(1/ε))` repetitions are necessary for small `ε`. -/

public section
noncomputable section

namespace ApproximateDuality

open scoped BigOperators

/-! ## Repeated sums of one bit -/

/-- **Repeated sums on one bit.** For any list of laws on `ZMod 2` with sum law `P`, the
`t`-fold repetition has mass `(1 + β^t)/2` at zero and `(1 - β^t)/2` at one, where
`β = P(0) - P(1)` is the bias of `P`. -/
theorem repeatedMass_bit {k : ℕ} (p : Fin k → Law (ZMod 2)) (t : ℕ) :
    repeatedMass p t 0 = (1 + (sumMass p 0 - sumMass p 1) ^ t) / 2 ∧
      repeatedMass p t 1 = (1 - (sumMass p 0 - sumMass p 1) ^ t) / 2 := by
  have htot : sumMass p 0 + sumMass p 1 = 1 := by
    rw [← sum_zmod_two (sumMass p)]
    exact sumMass_total p
  have h01 : (0 : ZMod 2) - 1 = 1 := by decide
  have h0ne : (0 : ZMod 2) ≠ 1 := by decide
  induction t with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp [repeatedMass]
    · simp [repeatedMass, h0ne]
  | succ t ih =>
    rw [repeatedMass_succ, repeatedMass_succ, sum_zmod_two, sum_zmod_two]
    simp only [sub_zero, h01, sub_self]
    rw [ih.1, ih.2]
    constructor
    · linear_combination htot / 2
    · linear_combination htot / 2

variable {s : ℝ} {p : Fin 1 → Law (ZMod 2)}

/-- The Bernoulli bit takes the value zero with probability `1 - 1/(2s)`. -/
private theorem bit_mass_zero (hp : (p 0).mass 1 = 1 / (2 * s)) :
    (p 0).mass 0 = 1 - 1 / (2 * s) := by
  have h := (p 0).total
  rw [sum_zmod_two] at h
  linarith

/-- The Bernoulli bit has bias `1 - 1/s`. -/
private theorem bit_sumMass_sub (hp : (p 0).mass 1 = 1 / (2 * s)) :
    sumMass p 0 - sumMass p 1 = 1 - 1 / s := by
  rw [sumMass_fin_one, sumMass_fin_one, bit_mass_zero hp, hp]
  ring

/-- **Zero probability.** After `t` draws of the Bernoulli bit of parameter `1/(2s)`, the sum
is zero with probability exactly `(1 + (1 - 1/s)^t)/2`. -/
theorem bit_repeatedMass_zero (hp : (p 0).mass 1 = 1 / (2 * s)) (t : ℕ) :
    repeatedMass p t 0 = (1 + (1 - 1 / s) ^ t) / 2 := by
  rw [(repeatedMass_bit p t).1, bit_sumMass_sub hp]

/-- After `t` draws of the Bernoulli bit the sum is one with probability
`(1 - (1 - 1/s)^t)/2`. -/
theorem bit_repeatedMass_one (hp : (p 0).mass 1 = 1 / (2 * s)) (t : ℕ) :
    repeatedMass p t 1 = (1 - (1 - 1 / s) ^ t) / 2 := by
  rw [(repeatedMass_bit p t).2, bit_sumMass_sub hp]

/-- **Bias.** The sum of `t` draws of the Bernoulli bit has bias `(1 - 1/s)^t`. -/
theorem bit_bias (hp : (p 0).mass 1 = 1 / (2 * s)) (t : ℕ) :
    repeatedMass p t 0 - repeatedMass p t 1 = (1 - 1 / s) ^ t := by
  rw [bit_repeatedMass_zero hp, bit_repeatedMass_one hp]
  ring

/-- **Most likely value.** For `s ≥ 2` the largest atom of the sum of `t` draws of the
Bernoulli bit is its probability `(1 + (1 - 1/s)^t)/2` of zero. -/
theorem bit_isGreatest (hs : 2 ≤ s) (hp : (p 0).mass 1 = 1 / (2 * s)) (t : ℕ) :
    IsGreatest (Set.range (repeatedMass p t)) ((1 + (1 - 1 / s) ^ t) / 2) := by
  have hr : 0 ≤ 1 - 1 / s := by
    rw [sub_nonneg, div_le_one (by linarith)]
    linarith
  have hrt := pow_nonneg hr t
  refine ⟨⟨0, bit_repeatedMass_zero hp t⟩, ?_⟩
  rintro _ ⟨z, rfl⟩
  rcases zmod_two_eq_zero_or_one z with rfl | rfl
  · rw [bit_repeatedMass_zero hp]
  · rw [bit_repeatedMass_one hp]
    linarith

/-- **Min-entropy deficit.** The min-entropy `-log P^{*t}(0)` of the sum of `t` draws of the
Bernoulli bit is `1 - log(1 + (1 - 1/s)^t)`, a deficit of `log(1 + (1 - 1/s)^t)` from
`M_s = 1`. -/
theorem bit_minEntropy (hs : 2 ≤ s) (hp : (p 0).mass 1 = 1 / (2 * s)) (t : ℕ) :
    -bits (repeatedMass p t 0) = 1 - bits (1 + (1 - 1 / s) ^ t) := by
  have hr : 0 ≤ 1 - 1 / s := by
    rw [sub_nonneg, div_le_one (by linarith)]
    linarith
  have hpos : 0 < 1 + (1 - 1 / s) ^ t := by positivity
  rw [bit_repeatedMass_zero hp, bits_div hpos two_pos, bits_two]
  ring

/-! ## The minimum `M_s` -/

/-- The natural logarithm of two is less than `3/4`, since `e^{3/4} ≥ 1 + 3/4 + 9/32 > 2`. -/
private theorem log_two_lt_three_quarters : Real.log 2 < 3 / 4 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4)
  norm_num at h
  linarith

/-- **`M_s = 1` for one Bernoulli bit.** For `s ≥ 2` and the Bernoulli bit of parameter
`1/(2s)`, the least test cost `log |B| + s H₂(q_B X₁)` over subgroups `B ≤ ZMod 2` is `1`.
The whole group costs one bit, and the trivial subgroup costs `s H₂(X₁) ≥ 1` because
`(1 - 1/s + 1/(2s²))^s ≤ e^{-3/4} < 1/2`. -/
theorem bit_minimum (hs : 2 ≤ s) (hp : (p 0).mass 1 = 1 / (2 * s)) :
    IsLeast (Set.range fun B : AddSubgroup (ZMod 2) =>
      logSize B + s * ∑ i, collision (p i) B) 1 := by
  have h0 := bit_mass_zero hp
  have hs0 : 0 < s := by linarith
  have htop_of : ∀ B : AddSubgroup (ZMod 2), (1 : ZMod 2) ∈ B → B = ⊤ := fun B h1 =>
    (AddSubgroup.eq_top_iff' B).mpr fun x => by
      rcases zmod_two_eq_zero_or_one x with rfl | rfl
      · exact B.zero_mem
      · exact h1
  have htop : logSize (⊤ : AddSubgroup (ZMod 2)) = 1 := by
    rw [logSize, AddSubgroup.card_top, Nat.card_eq_fintype_card, ZMod.card]
    exact_mod_cast bits_two
  have hctop : collision (p 0) ⊤ = 0 := by
    have hc : ∀ x, cosetMass (p 0) ⊤ x = 1 := fun x => by
      simp [cosetMass, (p 0).total]
    simp [collision, hc, (p 0).total, bits_one]
  refine ⟨⟨⊤, ?_⟩, ?_⟩
  · simp only [Fin.sum_univ_one]
    rw [htop, hctop, mul_zero, add_zero]
  rintro _ ⟨B, rfl⟩
  simp only [Fin.sum_univ_one]
  by_cases h1 : (1 : ZMod 2) ∈ B
  · rw [htop_of B h1, htop]
    have := mul_nonneg hs0.le (collision_nonneg (p 0) ⊤)
    linarith
  -- Otherwise `B` is trivial and the cost is `s H₂(X₁)`.
  have hcm : ∀ x, cosetMass (p 0) B x = (p 0).mass x := by
    intro x
    rw [cosetMass, Finset.sum_eq_single x]
    · rw [sub_self, ite_eq_left B.zero_mem]
    · intro z _ hz
      refine ite_eq_right fun hzB => h1 ?_
      rcases zmod_two_eq_zero_or_one (z - x) with h | h
      · exact absurd (sub_eq_zero.mp h) hz
      · rwa [h] at hzB
    · intro hx
      exact absurd (Finset.mem_univ x) hx
  set w := (p 0).mass 0 * (p 0).mass 0 + (p 0).mass 1 * (p 0).mass 1 with hw
  have hcol : collision (p 0) B = -bits w := by
    simp only [collision, hcm, sum_zmod_two, hw]
  have hwpos : 0 < w := by
    rw [hw, hp]
    have : 0 < 1 / (2 * s) := by positivity
    nlinarith [mul_self_nonneg ((p 0).mass 0)]
  have hsw : s * (1 - w) = 1 - 1 / (2 * s) := by
    rw [hw, h0, hp]
    field_simp
    ring
  have hquarter : 1 / (2 * s) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hlog : Real.log w ≤ w - 1 := Real.log_le_sub_one_of_pos hwpos
  have hl2 := log_two_lt_three_quarters
  have hl0 := log_two_pos'
  have hkey : Real.log 2 ≤ s * -Real.log w := by
    nlinarith [mul_le_mul_of_nonneg_left (show 1 - w ≤ -Real.log w by linarith) hs0.le]
  have hcost : 1 ≤ s * collision (p 0) B := by
    rw [hcol, bits]
    calc (1 : ℝ) = Real.log 2 / Real.log 2 := (div_self hl0.ne').symm
      _ ≤ (s * -Real.log w) / Real.log 2 := div_le_div_of_nonneg_right hkey hl0.le
      _ = s * -(Real.log w / Real.log 2) := by ring
  linarith [logSize_nonneg B]

/-! ## Logarithmically many repetitions are necessary -/

/-- For `s ≥ 2`, `2^{-2/s} ≤ 1 - 1/s`, by concavity of `x ↦ (1/2)^x` on `[0, 1]`. -/
private theorem two_rpow_neg_le_bit (hs : 2 ≤ s) : (2 : ℝ) ^ (-(2 / s)) ≤ 1 - 1 / s := by
  have hs0 : 0 < s := by linarith
  have h := rpow_one_add_le_one_add_mul_self (by norm_num : (-1 : ℝ) ≤ -(1 / 2))
    (div_nonneg zero_le_two hs0.le) ((div_le_one hs0).mpr hs)
  rw [Real.rpow_neg zero_le_two, ← Real.inv_rpow zero_le_two]
  have h2 : (1 : ℝ) + -(1 / 2) = 2⁻¹ := by norm_num
  rw [h2] at h
  calc (2⁻¹ : ℝ) ^ (2 / s) ≤ 1 + 2 / s * -(1 / 2) := h
    _ = 1 - 1 / s := by ring

/-- **`-log(1 - 1/s) ≍ 1/s`.** For `s ≥ 2`, `1/s ≤ -log(1 - 1/s) ≤ 2/s`. -/
theorem bit_rate (hs : 2 ≤ s) : 1 / s ≤ -bits (1 - 1 / s) ∧ -bits (1 - 1 / s) ≤ 2 / s := by
  have hs0 : 0 < s := by linarith
  have hr : 0 < 1 - 1 / s := by
    rw [sub_pos, div_lt_one hs0]
    linarith
  refine ⟨?_, ?_⟩
  · have hlog := Real.log_le_sub_one_of_pos hr
    have hl2 := log_two_lt_three_quarters
    have hl0 := log_two_pos'
    have hinv : 0 < 1 / s := by positivity
    rw [bits, le_neg, div_le_iff₀ hl0]
    nlinarith
  · have h := bits_le_bits (Real.rpow_pos_of_pos two_pos _) (two_rpow_neg_le_bit hs)
    rw [bits_rpow_two] at h
    linarith

/-- **`Ω(s log(1/ε))` repetitions are necessary.** For `s ≥ 2` and the Bernoulli bit of
parameter `1/(2s)`, if `t` repetitions reach min-entropy `(1 - ε) M_s` for some `ε > 0`, then
`t ≥ s log(1/ε) / 2`. -/
theorem bit_repetitions (hs : 2 ≤ s) (hp : (p 0).mass 1 = 1 / (2 * s)) {M : ℝ}
    (hM : IsLeast (Set.range fun B : AddSubgroup (ZMod 2) =>
      logSize B + s * ∑ i, collision (p i) B) M)
    {ε : ℝ} (hε : 0 < ε) (t : ℕ)
    (ht : ∀ z, repeatedMass p t z ≤ (2 : ℝ) ^ (-((1 - ε) * M))) :
    s * bits (1 / ε) / 2 ≤ t := by
  have hs0 : 0 < s := by linarith
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  rcases le_or_gt 1 ε with hε1 | hε1
  · have hb : bits (1 / ε) ≤ 0 :=
      bits_nonpos (by positivity) ((div_le_one hε).mpr hε1)
    nlinarith
  have hM1 : M = 1 := hM.unique (bit_minimum hs hp)
  have h0 := ht 0
  rw [hM1, bit_repeatedMass_zero hp, show -((1 - ε) * 1) = ε + -1 by ring,
    Real.rpow_add two_pos, Real.rpow_neg_one] at h0
  -- `2^ε ≤ 1 + ε` by concavity, so `(1 - 1/s)^t ≤ ε`.
  have hbern := rpow_one_add_le_one_add_mul_self (by norm_num : (-1 : ℝ) ≤ 1) hε.le
    hε1.le
  norm_num at hbern
  have hrt : (1 - 1 / s) ^ t ≤ ε := by linarith
  -- `(1 - 1/s)^t ≥ 2^{-2t/s}`.
  have hlow : ((2 : ℝ) ^ (-(2 / s))) ^ t ≤ (1 - 1 / s) ^ t :=
    pow_le_pow_left₀ (Real.rpow_nonneg zero_le_two _) (two_rpow_neg_le_bit hs) t
  rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two] at hlow
  have hb := bits_le_bits (Real.rpow_pos_of_pos two_pos _) (hlow.trans hrt)
  rw [bits_rpow_two] at hb
  have hb' : -(2 * (t : ℝ)) ≤ s * bits ε := by
    have h := mul_le_mul_of_nonneg_left hb hs0.le
    have hsne : s ≠ 0 := hs0.ne'
    rwa [show s * (-(2 / s) * t) = -(2 * t) by field_simp] at h
  rw [one_div, bits_inv]
  linarith

/-! ## The one-bit example -/

/-- For every real `s ≥ 2` there is a Bernoulli bit of parameter `1/(2s)`. -/
theorem exists_bit_law (hs : 2 ≤ s) : ∃ p : Fin 1 → Law (ZMod 2), (p 0).mass 1 = 1 / (2 * s) := by
  have h0 : 0 ≤ 1 / (2 * s) := div_nonneg zero_le_one (by linarith)
  have h1 : 1 / (2 * s) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  exact ⟨fun _ => ⟨bitMass (1 / (2 * s)), bitMass_nonneg h0 h1, sum_bitMass _⟩, bitMass_one _⟩

/-- **One bit (main §1, after Theorem 1.5).** Take `k = 1` and `X₁` Bernoulli of parameter
`1/(2s)` on `ZMod 2`, `s ≥ 2`. Then `M_s = 1`. After `t` draws the sum is zero with probability
exactly `(1 + (1 - 1/s)^t)/2`, its bias is `(1 - 1/s)^t`, zero is its most likely value, and its
min-entropy is `1 - log(1 + (1 - 1/s)^t)`. Reaching min-entropy `(1 - ε) M_s` with `ε > 0`
needs `t ≥ s log(1/ε) / 2`, so the logarithm in `q^{C'} s log(2/ε)` is necessary. -/
theorem one_bit (hs : 2 ≤ s) (p : Fin 1 → Law (ZMod 2)) (hp : (p 0).mass 1 = 1 / (2 * s)) :
    IsLeast (Set.range fun B : AddSubgroup (ZMod 2) =>
      logSize B + s * ∑ i, collision (p i) B) 1 ∧
    ∀ t : ℕ, repeatedMass p t 0 = (1 + (1 - 1 / s) ^ t) / 2 ∧
      repeatedMass p t 0 - repeatedMass p t 1 = (1 - 1 / s) ^ t ∧
      (∀ z, repeatedMass p t z ≤ repeatedMass p t 0) ∧
      -bits (repeatedMass p t 0) = 1 - bits (1 + (1 - 1 / s) ^ t) ∧
      ∀ ε : ℝ, 0 < ε → (∀ z, repeatedMass p t z ≤ (2 : ℝ) ^ (-((1 - ε) * 1))) →
        s * bits (1 / ε) / 2 ≤ t := by
  have hmin := bit_minimum hs hp
  refine ⟨hmin, fun t => ⟨bit_repeatedMass_zero hp t, bit_bias hp t, fun z => ?_,
    bit_minEntropy hs hp t, fun ε hε ht => bit_repetitions hs hp hmin hε t ht⟩⟩
  rw [bit_repeatedMass_zero hp]
  exact (bit_isGreatest hs hp t).2 ⟨z, rfl⟩

end ApproximateDuality
