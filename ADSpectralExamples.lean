module

public import ADSpectralProofs
public import ADExamples
import ADBit
import ADSharp

/-! # Examples for the spectral statements of Section 8

Concrete inputs for the five claims of `ApproximateDuality.lean`, all on the two-point group
`ZMod 2`, which is killed by `q = 2` and paired with itself by the perfect `bitPairing`.

* Apply `lemNine`, `lemRel`, `lemSpec` and `fourierSum` to the one-entry list of the
  Bernoulli bit `Dependent.quarterBit` of parameter `1/4` at scale `s = 2` and least cost
  `M₂ = 1`. Each length uses the constant from the corresponding theorem.
* The claim `tilt` is applied to the Bernoulli bit `biasedBit` of parameter
  `2/5`, which is spread with parameter `0.9` and has positive deficit `log(26/25)`. Both
  clauses are evaluated: the coset bound on the whole dual group, and the cost of the tilted
  law `tiltedBit` at `R = 1` on the trivial subgroup. -/

public section
noncomputable section

namespace ApproximateDuality.SpectralExamples

open Classical

/-- The least cost `M₂` of the one-entry list of the shared Bernoulli bit `quarterBit` of
parameter `1/4 = 1/(2·2)` is `1`, attained by the whole group. -/
theorem quarterBit_least :
    IsLeast (Set.range fun B : AddSubgroup (ZMod 2) =>
      logSize B + 2 * ∑ _i : Fin 1, collision Dependent.quarterBit B) 1 :=
  bit_minimum (p := fun _ => Dependent.quarterBit) le_rfl (by
    have h1 : (1 : ZMod 2) ≠ 0 := by decide
    show (if (1 : ZMod 2) = 0 then (3 : ℝ) / 4 else 1 / 4) = 1 / (2 * 2)
    rw [ite_eq_right h1]
    norm_num)

/-- **`lem:nine`, ordinary inputs.** For every value of the absolute constant `C` there is a
length `t ≥ 2^C s`, and together with it `q = 2` kills `ZMod 2`, the list of length `k = 1`
consists of `quarterBit`, `s = 2 ≥ 1`, and `M = 1` is the least cost `M₂`. -/
theorem lemNine_verified_input : ∀ C : ℝ, ∃ t : ℕ,
    2 ≤ (2 : ℕ) ∧ (∀ x : ZMod 2, (2 : ℕ) • x = 0) ∧ 1 ≤ (1 : ℕ) ∧ (1 : ℝ) ≤ 2 ∧
    IsLeast (Set.range fun B : AddSubgroup (ZMod 2) =>
      logSize B + 2 * ∑ _i : Fin 1, collision Dependent.quarterBit B) 1 ∧
    ((2 : ℕ) : ℝ) ^ C * 2 ≤ t := by
  intro C
  exact
    ⟨⌈((2 : ℕ) : ℝ) ^ C * 2⌉₊, le_rfl, by decide, le_rfl, one_le_two, quarterBit_least,
      Nat.le_ceil _⟩

/-- **`lem:rel`, ordinary inputs.** The law `Y = quarterBit` on `ZMod 2` is spread with
parameter `β = 1/2`: `collision Y B ≥ (1 - logSize B)/2` for every subgroup `B`, which is the
bound `M₂ = 1`. Its deficit `1 - H₂(Y) = 1 - log(8/5)` is positive. For every value of the
absolute constant `C` there is a length `t ≥ 2^C/β`. -/
theorem lemRel_verified_input : ∀ C : ℝ, ∃ t : ℕ,
    2 ≤ (2 : ℕ) ∧ (∀ x : ZMod 2, (2 : ℕ) • x = 0) ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 ∧
    (∀ B : AddSubgroup (ZMod 2),
      1 / 2 * (bits (Fintype.card (ZMod 2)) - logSize B) ≤ collision Dependent.quarterBit B) ∧
    ((2 : ℕ) : ℝ) ^ C / (1 / 2) ≤ t := by
  intro C
  refine ⟨⌈((2 : ℕ) : ℝ) ^ C / (1 / 2)⌉₊, le_rfl, by decide, by norm_num, by norm_num,
    fun B => ?_, Nat.le_ceil _⟩
  have h := quarterBit_least.2 ⟨B, rfl⟩
  simp only [Fin.sum_univ_one] at h
  rw [ZMod.card, Nat.cast_ofNat, bits_two]
  linarith

/-- **`lem:spec`, ordinary inputs.** The pairing `bitPairing` is perfect on `ZMod 2`, which
`q = 2` kills; the list of length `k = 1` consists of `quarterBit` with `s = 2` and least cost
`M₂ = 1`; the weight `f(x) = (-1)^x` has modulus one; and `u = 1 > 0`. None of these
hypotheses involves the absolute constant. -/
theorem lemSpec_verified_input :
    2 ≤ (2 : ℕ) ∧ (∀ x : ZMod 2, (2 : ℕ) • x = 0) ∧ perfect bitPairing ∧ 1 ≤ (1 : ℕ) ∧
    (1 : ℝ) ≤ 2 ∧
    IsLeast (Set.range fun B : AddSubgroup (ZMod 2) =>
      logSize B + 2 * ∑ _i : Fin 1, collision Dependent.quarterBit B) 1 ∧
    (∀ x, ‖binarySign x‖ ≤ 1) ∧ (0 : ℝ) < 1 :=
  ⟨le_rfl, by decide, perfect_bitPairing, le_rfl, one_le_two, quarterBit_least,
    fun x => (norm_binarySign x).le, one_pos⟩

/-- **`fourier-sum`, ordinary inputs.** The data of `lemSpec_verified_input` without the weight,
and for every value of the absolute constant `C` a length `t` with
`T = t/(2^C s) ≥ 8 C`. -/
theorem fourierSum_verified_input : ∀ C : ℝ, ∃ t : ℕ,
    2 ≤ (2 : ℕ) ∧ (∀ x : ZMod 2, (2 : ℕ) • x = 0) ∧ perfect bitPairing ∧ 1 ≤ (1 : ℕ) ∧
    (1 : ℝ) ≤ 2 ∧
    IsLeast (Set.range fun B : AddSubgroup (ZMod 2) =>
      logSize B + 2 * ∑ _i : Fin 1, collision Dependent.quarterBit B) 1 ∧
    8 * C ≤ (t : ℝ) / (((2 : ℕ) : ℝ) ^ C * 2) := by
  intro C
  exact
    ⟨⌈8 * C * (((2 : ℕ) : ℝ) ^ C * 2)⌉₊, le_rfl, by decide, perfect_bitPairing, le_rfl,
      one_le_two, quarterBit_least,
      (le_div_iff₀ (mul_pos (Real.rpow_pos_of_pos (by norm_num) C) two_pos)).mpr
        (Nat.le_ceil _)⟩

/-- The repeated quarter bit reaches at least nine tenths of a bit of collision entropy. -/
theorem lemNine_applied :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ t : ℕ, (2 : ℝ) ^ C * 2 ≤ t ∧
      9 / 10 ≤ -bits (∑ z, repeatedMass (fun _ : Fin 1 => Dependent.quarterBit) t z ^ 2) := by
  obtain ⟨C, hC, h⟩ := Spectral.lemNine_verified
  obtain ⟨t, hq, kill, hk, hs, hM, ht⟩ := lemNine_verified_input C
  refine ⟨C, hC, t, ?_, ?_⟩
  · simpa only [Nat.cast_ofNat] using ht
  simpa only [mul_one] using
    h 2 hq (ZMod 2) kill 1 hk (fun _ => Dependent.quarterBit) 2 1 hs hM t ht

/-- The sum of quarter bits retains at most a quarter of the original collision entropy deficit. -/
theorem lemRel_applied :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ t : ℕ, (2 : ℝ) ^ C * 2 ≤ t ∧
      1 + bits (∑ z, sumMass (fun _ : Fin t => Dependent.quarterBit) z ^ 2) ≤
        (1 + bits (5 / 8)) / 4 := by
  obtain ⟨C, hC, h⟩ := Spectral.lemRel_verified
  obtain ⟨t, hq, kill, hβ, hβ1, hspread, ht⟩ := lemRel_verified_input C
  have hsq : ∑ z, Dependent.quarterBit.mass z ^ 2 = 5 / 8 := by
    norm_num [sum_zmod_two, Dependent.quarterBit]
  refine ⟨C, hC, t, ?_, ?_⟩
  · simpa only [Nat.cast_ofNat, div_div_eq_mul_div, div_one] using ht
  simpa only [ZMod.card, Nat.cast_ofNat, bits_two, sub_neg_eq_add, hsq] using
    h 2 hq (ZMod 2) kill Dependent.quarterBit (1 / 2) hβ hβ1 hspread t ht

/-- At threshold one half, the weighted spectrum has the bound for scale two and cost one. -/
theorem lemSpec_applied :
    ∃ C : ℝ, 1 ≤ C ∧
      let K := (2 : ℝ) ^ C * 2
      let coeff (y : ZMod 2) :=
        ∑ x, (Dependent.quarterBit.mass x : ℂ) * binarySign x * bitPairing x y
      ((Finset.univ.filter fun y => 1 / 2 ≤ ‖coeff y‖).card : ℝ) ≤
        (2 : ℝ) ^ (C * K * bits (2 + 1 / K)) := by
  obtain ⟨C, hC, h⟩ := Spectral.lemSpec_verified
  obtain ⟨hq, kill, he, hk, hs, hM, hf, hu⟩ := lemSpec_verified_input
  refine ⟨C, hC, ?_⟩
  simpa only [sumMass_single, ZMod.card, Nat.cast_ofNat, bits_two, sub_self, zero_add, mul_one,
    Real.rpow_neg_one, one_div] using h 2 hq (ZMod 2) (ZMod 2) kill bitPairing he 1 hk
      (fun _ => Dependent.quarterBit) 2 1 hs hM binarySign hf 1 hu

/-- The Fourier sum for the quarter bit has no ambient-size term because its least cost is one. -/
theorem fourierSum_applied :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ t : ℕ,
      let T := (t : ℝ) / ((2 : ℝ) ^ C * 2)
      8 * C ≤ T ∧
        ∑ y, ‖∑ x, (Dependent.quarterBit.mass x : ℂ) * bitPairing x y‖ ^ t ≤
          (2 : ℝ) ^ (8 * C * (2 : ℝ) ^ (-(T / (2 * C)))) := by
  obtain ⟨C, hC, h⟩ := Spectral.fourierSum_verified
  obtain ⟨t, hq, kill, he, hk, hs, hM, ht⟩ := fourierSum_verified_input C
  refine ⟨C, hC, t, ?_, ?_⟩
  · simpa only [Nat.cast_ofNat] using ht
  · simpa only [sumMass_single, ZMod.card, Nat.cast_ofNat, bits_two, sub_self, zero_add, mul_one]
      using h 2 hq (ZMod 2) (ZMod 2) kill bitPairing he 1 hk
        (fun _ => Dependent.quarterBit) 2 1 hs hM t ht

/-- A Bernoulli bit of parameter `2/5` on `ZMod 2`: mass `3/5` at `0` and `2/5` at `1`. -/
@[expose] def biasedBit : Law (ZMod 2) where
  mass x := if x = 0 then 3 / 5 else 2 / 5
  nonneg x := by split_ifs <;> norm_num
  total := by
    rw [show ∑ x : ZMod 2, (if x = 0 then (3 : ℝ) / 5 else 2 / 5) = 3 / 5 + 2 / 5 from
      Fin.sum_univ_two _]
    norm_num

/-- The collision probability of `biasedBit` is `9/25 + 4/25 = 13/25`. -/
theorem biasedBit_sum_sq : ∑ x, biasedBit.mass x ^ 2 = 13 / 25 := by
  have h1 : (1 : ZMod 2) ≠ 0 := by decide
  rw [sum_zmod_two]
  show (if (0 : ZMod 2) = 0 then (3 : ℝ) / 5 else 2 / 5) ^ 2 +
    (if (1 : ZMod 2) = 0 then (3 : ℝ) / 5 else 2 / 5) ^ 2 = 13 / 25
  rw [ite_eq_left rfl, ite_eq_right h1]
  norm_num

/-- `biasedBit` is spread with parameter `0.9`: its collision entropy `log(25/13) ≈ 0.94` is at
least `0.9`, and the whole group costs nothing. -/
theorem biasedBit_spread (B : AddSubgroup (ZMod 2)) :
    9 / 10 * (bits (Fintype.card (ZMod 2)) - logSize B) ≤ collision biasedBit B := by
  rw [ZMod.card, Nat.cast_ofNat, bits_two]
  by_cases h1 : (1 : ZMod 2) ∈ B
  · have hB : B = ⊤ := (AddSubgroup.eq_top_iff' B).mpr fun x => by
      rcases zmod_two_eq_zero_or_one x with rfl | rfl
      · exact B.zero_mem
      · exact h1
    have htop : logSize (⊤ : AddSubgroup (ZMod 2)) = 1 := by
      rw [logSize, AddSubgroup.card_top, Nat.card_eq_fintype_card, ZMod.card]
      exact_mod_cast bits_two
    rw [hB, htop, sub_self, mul_zero]
    exact collision_nonneg _ _
  · have hB : B = ⊥ := (AddSubgroup.eq_bot_iff_forall B).mpr fun x hx => by
      rcases zmod_two_eq_zero_or_one x with rfl | rfl
      · rfl
      · exact absurd hx h1
    have h := bits_le_bits (by norm_num) (show (13 / 25 : ℝ) ^ 10 ≤ ((2 : ℝ) ^ 9)⁻¹ by norm_num)
    rw [bits_pow, bits_inv, bits_two_pow] at h
    push_cast at h
    rw [hB, collision_bot, biasedBit_sum_sq, Tuple.logSize_bot]
    linarith

/-- The absolute Fourier coefficients of `biasedBit` for `bitPairing` are `1` at the trivial
character and `3/5 - 2/5 = 1/5` at the other one. -/
theorem biasedBit_coeff (y : ZMod 2) :
    ‖∑ x, (biasedBit.mass x : ℂ) * bitPairing x y‖ = if y = 0 then 1 else 1 / 5 := by
  have h1 : (1 : ZMod 2) ≠ 0 := by decide
  have hm0 : biasedBit.mass 0 = 3 / 5 := by
    show (if (0 : ZMod 2) = 0 then (3 : ℝ) / 5 else 2 / 5) = 3 / 5
    exact ite_eq_left rfl
  have hm1 : biasedBit.mass 1 = 2 / 5 := by
    show (if (1 : ZMod 2) = 0 then (3 : ℝ) / 5 else 2 / 5) = 2 / 5
    exact ite_eq_right h1
  have hs0 : binarySign 0 = 1 := (binarySign_eq_one_iff 0).mpr rfl
  have hs1 : binarySign 1 = -1 := by
    rw [binarySign_eq_ofReal, ite_eq_right h1]
    push_cast
    ring
  rw [sum_zmod_two, hm0, hm1]
  rcases zmod_two_eq_zero_or_one y with rfl | rfl
  · rw [bitPairing, bitPairing, mul_zero, mul_zero, hs0, ite_eq_left rfl,
      show ((3 / 5 : ℝ) : ℂ) * 1 + ((2 / 5 : ℝ) : ℂ) * 1 = ((1 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real]
    norm_num
  · rw [bitPairing, bitPairing, zero_mul, one_mul, hs0, hs1, ite_eq_right h1,
      show ((3 / 5 : ℝ) : ℂ) * 1 + ((2 / 5 : ℝ) : ℂ) * -1 = ((1 / 5 : ℝ) : ℂ) by
        push_cast; ring,
      Complex.norm_real]
    norm_num

/-- The tilted law of `biasedBit` at `R = 1`: masses proportional to the squared coefficients
`1` and `1/25`, that is `25/26` and `1/26`. -/
@[expose] def tiltedBit : Law (ZMod 2) where
  mass y := if y = 0 then 25 / 26 else 1 / 26
  nonneg y := by split_ifs <;> norm_num
  total := by
    rw [show ∑ y : ZMod 2, (if y = 0 then (25 : ℝ) / 26 else 1 / 26) = 25 / 26 + 1 / 26 from
      Fin.sum_univ_two _]
    norm_num

/-- The squared coefficients of `biasedBit` sum to `N₁ = 1 + 1/25 = 26/25`. -/
theorem biasedBit_moment :
    ∑ y, ‖∑ x, (biasedBit.mass x : ℂ) * bitPairing x y‖ ^ (2 * 1) = 26 / 25 := by
  have h1 : (1 : ZMod 2) ≠ 0 := by decide
  rw [sum_zmod_two, biasedBit_coeff, biasedBit_coeff, ite_eq_left rfl, ite_eq_right h1]
  norm_num

/-- **Claim `tilt` at a spread law with positive deficit.** Apply `tilt_verified` to the
pairing `bitPairing` of `ZMod 2` with itself and the law `P = biasedBit`, spread with parameter
`0.9`. The coset bound on the whole dual group reads `∑_y φ(y)² = 26/25 ≤ 2^{1/10}`. At `R = 1`
the hypothesis `bits N₁ ≥ deficit/4` holds, since `bits N₁` equals the deficit `log(26/25) > 0`,
and the tilted law `tiltedBit` satisfies `2 · deficit ≤ logSize V + 8 collision T V` at the
trivial subgroup `V`. -/
theorem tilt_verified_input :
    let φ (y : ZMod 2) : ℝ := ‖∑ x, (biasedBit.mass x : ℂ) * bitPairing x y‖
    let deficit := bits (Fintype.card (ZMod 2)) - -bits (∑ x, biasedBit.mass x ^ 2)
    (∑ y, if y - 0 ∈ (⊤ : AddSubgroup (ZMod 2)) then φ y ^ 2 else 0) ≤
        (2 : ℝ) ^ (logSize (⊤ : AddSubgroup (ZMod 2)) / 10) ∧
      2 * deficit ≤ logSize (⊥ : AddSubgroup (ZMod 2)) + 8 * collision tiltedBit ⊥ ∧
      0 < deficit := by
  have h1 : (1 : ZMod 2) ≠ 0 := by decide
  have hdef : bits (Fintype.card (ZMod 2)) - -bits (∑ x, biasedBit.mass x ^ 2) =
      bits (26 / 25) := by
    rw [ZMod.card, Nat.cast_ofNat, biasedBit_sum_sq,
      show (26 / 25 : ℝ) = 2 * (13 / 25) by norm_num, bits_mul (by norm_num) (by norm_num)]
    ring
  exact ⟨(Spectral.tilt_verified (ZMod 2) (ZMod 2) bitPairing perfect_bitPairing biasedBit
      biasedBit_spread).1 ⊤ 0,
    (Spectral.tilt_verified (ZMod 2) (ZMod 2) bitPairing perfect_bitPairing biasedBit
      biasedBit_spread).2 1 le_rfl
      (by
        rw [hdef, biasedBit_moment]
        have h := bits_nonneg (show (1 : ℝ) ≤ 26 / 25 by norm_num)
        linarith)
      tiltedBit
      (fun y => by
        beta_reduce
        rw [biasedBit_moment, biasedBit_coeff]
        rcases zmod_two_eq_zero_or_one y with rfl | rfl
        · show (if (0 : ZMod 2) = 0 then (25 : ℝ) / 26 else 1 / 26) = _
          rw [ite_eq_left rfl, ite_eq_left rfl]
          norm_num
        · show (if (1 : ZMod 2) = 0 then (25 : ℝ) / 26 else 1 / 26) = _
          rw [ite_eq_right h1, ite_eq_right h1]
          norm_num)
      ⊥,
    by
      rw [hdef]
      exact div_pos (Real.log_pos (by norm_num)) (Real.log_pos one_lt_two)⟩

end ApproximateDuality.SpectralExamples
