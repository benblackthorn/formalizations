module

public import ADWeights
public import ADFixed
public import ADResults
import ADSharp
import ADWalsh

/-! Ordinary inputs for Theorems 1.1 through 1.5, 2.1 and 7.1.
The first conjuncts instantiate the reductions.
The remaining conjuncts check all ordinary hypotheses at one input per estimate. -/

public section
noncomputable section
namespace ApproximateDuality.Examples

/-- A uniform input in binary dimension one. -/
@[expose] def bit : Law (Fin 1 → ZMod 2) :=
  uniformLaw Finset.univ Finset.univ_nonempty

/-- Summing over the two possible inputs. -/
theorem sum_bit {M : Type} [AddCommMonoid M] (f : (Fin 1 → ZMod 2) → M) :
    ∑ x, f x = f 0 + f 1 := by
  rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) (ZMod 2)).symm f, sum_zmod_two]
  rfl

/-- Two equiprobable atoms. -/
theorem bit_mass (x : Fin 1 → ZMod 2) : bit.mass x = 1 / 2 := by
  simp [bit, uniformLaw_mass, one_div]

/-- The hypothesis of the binary estimate is attained at equality. -/
theorem binary_example :
    binary ∧
    1 ≤ (1 : ℕ) ∧ 0 ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ (1 : ℕ) ∧
    (2 : ℝ) ^ (-(1 : ℝ)) =
      |∑ x, ∑ y, bit.mass x * bit.mass y * (if dot x y = 0 then 1 else -1)| := by
  refine ⟨binary_of_duality duality_holds, ?_⟩
  norm_num [sum_bit, bit_mass, dot, Real.rpow_neg_one]

/-- The same laws with the sign pairing meet the hypotheses for characters. -/
theorem duality_example :
    duality ∧
    2 ≤ (2 : ℕ) ∧ (∀ x : Fin 1 → ZMod 2, 2 • x = 0) ∧ perfect (signPairing 1) ∧
    (∀ _x : Fin 1 → ZMod 2, ‖(1 : ℂ)‖ ≤ 1) ∧
    0 ≤ (1 : ℝ) ∧ 1 ≤ bits (Fintype.card (Fin 1 → ZMod 2)) ∧
    (2 : ℝ) ^ (-(1 : ℝ)) ≤
      ‖∑ x, ∑ y, (bit.mass x : ℂ) * bit.mass y * 1 * 1 * signPairing 1 x y‖ := by
  refine ⟨?_, ?_⟩
  · exact duality_of_scale (by
        obtain ⟨A, hA, h⟩ := list_scale_holds
        exact ⟨A, hA, fun q hq => (h q hq).single⟩)
  refine ⟨le_rfl, two_nsmul_binary, perfect_signPairing 1, fun _ => by simp,
    zero_le_one, by rw [bits_card_binary, Nat.cast_one], ?_⟩
  rw [norm_signBias, binary_example.2.2.2.2]

/-- A family of size two in dimension two, with both diagonal and off-diagonal pairs. -/
theorem matching_example :
    matching ∧
    2 ≤ (2 : ℕ) ∧ 1 ≤ (2 : ℕ) ∧
      (∀ i j, dot (unitFamily 2 2 i) (coUnitFamily 2 2 j) = 0 ↔ i = j) :=
  ⟨matching_of_duality duality_holds, ⟨le_rfl, one_le_two, unitFamily_matching le_rfl 2⟩⟩

/-- The diagonal law tests compression with two dependent coordinates. -/
@[expose] def diagonal : Law (Fin 2 → ZMod 2) := fairBit.map fun x _ => x

/-- Two different tuples have positive mass at the endpoint η = 1. -/
theorem compression_example :
    compression ∧
    2 ≤ (2 : ℕ) ∧ 1 ≤ (2 : ℕ) ∧ (∀ x : ZMod 2, 2 • x = 0) ∧
    0 < (1 : ℝ) ∧ (1 : ℝ) ≤ 1 ∧ 0 < diagonal.mass 0 ∧ 0 < diagonal.mass 1 := by
  refine ⟨?_, ?_⟩
  · exact compression_of_descent fun hq η A hη hη1 hA hM F _ _ hF p =>
        Tuple.descent hq η A hη hη1 hA hM _ F hF p id (Nat.lt_succ_self _)
  have h : (fun _ : Fin 2 => (1 : ZMod 2)) ≠ 0 :=
    fun he => one_ne_zero (congrFun he 0)
  have h' : (fun _ : Fin 2 => (0 : ZMod 2)) ≠ 1 :=
    fun he => zero_ne_one (congrFun he 0)
  refine ⟨le_rfl, one_le_two, by decide, zero_lt_one, le_rfl, ?_, ?_⟩ <;>
    change 0 < pmass fairBit.mass (fun x (_ : Fin 2) => x) _ <;>
    norm_num [pmass, sum_zmod_two, fairBit_mass, h, h'] <;>
    split <;> norm_num <;> exact ‹¬ _› rfl

/-- The two summands have different laws. -/
@[expose] def draws (i : Fin 2) : Law (ZMod 2) := if i = 0 then fairBit else fixedChar

/-- A nonconstant list for the sum estimates, including nonintegral scale and two repeats. -/
theorem sum_example :
    mixing ∧ repetition ∧
    2 ≤ (2 : ℕ) ∧ 1 ≤ (2 : ℕ) ∧ (∀ x : ZMod 2, 2 • x = 0) ∧
    1 ≤ (3 / 2 : ℝ) ∧ (draws 0).mass 0 = 1 / 2 ∧ (draws 1).mass 0 = 0 := by
  refine ⟨mixing_of_compression compression_holds, repetition_of_spectrum spectrum_holds, ?_⟩
  refine ⟨le_rfl, one_le_two, by decide, by norm_num, ?_, ?_⟩ <;>
    simp [draws, fairBit_mass, fixedChar_mass]

/-- A positive quotient test. Below half a bit the only possible kernel is trivial. -/
theorem growth_example :
    growth ∧
    2 ≤ (2 : ℕ) ∧ 1 ≤ (2 : ℕ) ∧ (∀ x : ZMod 2, 2 • x = 0) ∧
    0 < (1 : ℝ) ∧ 0 < (1 / 2 : ℝ) ∧
    (∀ H, logSize H ≤ 1 / 2 → 1 ≤ collision fairBit H) := by
  refine ⟨growth_of_mixing mixing_holds, ?_⟩
  refine ⟨le_rfl, one_le_two, by decide, zero_lt_one, by norm_num, ?_⟩
  intro H h
  have hb : H = ⊥ := by
    by_contra hne
    have hn : 2 ≤ Nat.card H := H.one_lt_card_iff_ne_bot.mpr hne
    have h1 : 1 ≤ logSize H := one_le_bits (by exact_mod_cast hn)
    linarith
  rw [hb, collision_bot, sum_zmod_two, fairBit_mass, fairBit_mass,
    show (1 / 2 : ℝ) ^ 2 + (1 / 2) ^ 2 = 2⁻¹ by norm_num, bits_inv, bits_two]
  norm_num

/-- The ordinary integer product on the one-dimensional cube. -/
@[expose] def product : Matrix (Fin 1 → ZMod 2) (Fin 1 → ZMod 2) ℤ :=
  fun x y => ∑ i, ((x i).val : ℤ) * (y i).val

/-- The integer example has positive correlation exponent and three agreeing pairs
out of four. Both offsets vanish. The bound covers all complex unit-ball weights. -/
theorem lift_example :
    integerLift ∧
    0 < (3 / 4 : ℝ) ∧ (3 / 4 : ℝ) ≤ 1 ∧ 0 < (1 / 2 : ℝ) ∧
    (∀ f g : (Fin 1 → ZMod 2) → ℂ, (∀ i, ‖f i‖ ≤ 1) → (∀ j, ‖g j‖ ≤ 1) →
      ‖∑ i, ∑ j, (bit.mass i : ℂ) * bit.mass j * f i * g j *
        (if product i j % 2 = 0 then 1 else -1)‖ ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ))) ∧
    (∃ s t : (Fin 1 → ZMod 2) → ℤ,
      3 / 4 ≤ ∑ i, ∑ j, if product i j = s i + t j then bit.mass i * bit.mass j else 0) := by
  refine ⟨integerLift_of_duality duality_holds, ?_⟩
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · intro f g hf hg
    have hex (i j : Fin 1 → ZMod 2) :
        (if product i j % 2 = 0 then (1 : ℂ) else -1) = dotPairing 2 1 i j :=
      paritySign_eq_dotPairing (intCast_sum_val_mul_val i j)
    simp_rw [hex]
    have h := (perfect_dotPairing 2 1).norm_sum_labels_le_rpow bit bit id id f g hf hg
    have ht : -bits (∑ x, (bit.map id).mass x ^ 2) = 1 := by
      unfold bit
      rw [sum_sq_map_of_injective _ _ Function.injective_id, sum_sq_uniformLaw,
        Finset.card_univ, bits_inv, neg_neg, bits_card_binary, Nat.cast_one]
    rw [ht, bits_card_binary, Nat.cast_one, add_sub_cancel_right] at h
    exact h
  · refine ⟨fun _ => 0, fun _ => 0, ?_⟩
    norm_num [sum_bit, product, bit_mass]
    split <;> norm_num

theorem lower_example :
    -bits (∑ z, (sumMass draws z) ^ 2) ≤ logSize (⊥ : AddSubgroup (ZMod 2)) +
      ∑ j, collision (draws j) ⊥ :=
  mixing_lower draws ⊥

theorem order_example :
    ∃ z, (2 : ℝ) ^ (-(-bits (∑ z, (repeatedMass draws 2 z) ^ 2))) ≤ repeatedMass draws 2 z :=
  repetition_order draws 2

theorem upper_example :
    -bits (∑ z, (repeatedMass draws 2 z) ^ 2) ≤ logSize (⊥ : AddSubgroup (ZMod 2)) +
      (2 : ℕ) * ∑ i, collision (draws i) ⊥ :=
  repetition_upper draws 2 ⊥

/- These projections collect the ordinary hypotheses at the inputs above. -/
theorem binary_input :
    1 ≤ (1 : ℕ) ∧ 0 ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ (1 : ℕ) ∧
    (2 : ℝ) ^ (-(1 : ℝ)) =
      |∑ x, ∑ y, bit.mass x * bit.mass y * (if dot x y = 0 then 1 else -1)| :=
  binary_example.2

theorem duality_input :
    2 ≤ (2 : ℕ) ∧ (∀ x : Fin 1 → ZMod 2, 2 • x = 0) ∧ perfect (signPairing 1) ∧
    (∀ _x : Fin 1 → ZMod 2, ‖(1 : ℂ)‖ ≤ 1) ∧
    0 ≤ (1 : ℝ) ∧ 1 ≤ bits (Fintype.card (Fin 1 → ZMod 2)) ∧
    (2 : ℝ) ^ (-(1 : ℝ)) ≤
      ‖∑ x, ∑ y, (bit.mass x : ℂ) * bit.mass y * 1 * 1 * signPairing 1 x y‖ :=
  duality_example.2

theorem matching_input :
    2 ≤ (2 : ℕ) ∧ 1 ≤ (2 : ℕ) ∧
      (∀ i j, dot (unitFamily 2 2 i) (coUnitFamily 2 2 j) = 0 ↔ i = j) :=
  matching_example.2

theorem compression_input :
    2 ≤ (2 : ℕ) ∧ 1 ≤ (2 : ℕ) ∧ (∀ x : ZMod 2, 2 • x = 0) ∧
    0 < (1 : ℝ) ∧ (1 : ℝ) ≤ 1 ∧ 0 < diagonal.mass 0 ∧ 0 < diagonal.mass 1 :=
  compression_example.2

theorem sum_input :
    2 ≤ (2 : ℕ) ∧ 1 ≤ (2 : ℕ) ∧ (∀ x : ZMod 2, 2 • x = 0) ∧
    1 ≤ (3 / 2 : ℝ) ∧ (draws 0).mass 0 = 1 / 2 ∧ (draws 1).mass 0 = 0 :=
  sum_example.2.2

theorem growth_input :
    2 ≤ (2 : ℕ) ∧ 1 ≤ (2 : ℕ) ∧ (∀ x : ZMod 2, 2 • x = 0) ∧
    0 < (1 : ℝ) ∧ 0 < (1 / 2 : ℝ) ∧
    (∀ H, logSize H ≤ 1 / 2 → 1 ≤ collision fairBit H) :=
  growth_example.2

theorem lift_input :
    0 < (3 / 4 : ℝ) ∧ (3 / 4 : ℝ) ≤ 1 ∧ 0 < (1 / 2 : ℝ) ∧
    (∀ f g : (Fin 1 → ZMod 2) → ℂ, (∀ i, ‖f i‖ ≤ 1) → (∀ j, ‖g j‖ ≤ 1) →
      ‖∑ i, ∑ j, (bit.mass i : ℂ) * bit.mass j * f i * g j *
        (if product i j % 2 = 0 then 1 else -1)‖ ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ))) ∧
    (∃ s t : (Fin 1 → ZMod 2) → ℤ,
      3 / 4 ≤ ∑ i, ∑ j, if product i j = s i + t j then bit.mass i * bit.mass j else 0) :=
  lift_example.2

/- Apply the estimates themselves to the data above, including the hypotheses
that occur after the choice of an absolute constant. -/

theorem binary_applied : ∃ C : ℝ, 1 ≤ C ∧ rectangle bit bit dot C := by
  obtain ⟨C, hC, h⟩ := binary_holds
  obtain ⟨hn, h₀, h₁, hb⟩ := binary_input
  exact ⟨C, hC, by simpa using h 1 bit bit 1 hn h₀ h₁ hb.le⟩

theorem matching_applied :
    ∃ C : ℝ, 1 ≤ C ∧ (2 : ℝ) ≤ 2 ^ ((2 : ℝ) ^ C * Real.sqrt 2) := by
  obtain ⟨C, hC, h⟩ := matching_holds
  obtain ⟨hm, hd, hu⟩ := matching_input
  exact ⟨C, hC, by simpa using h 2 2 2 hm hd _ _ hu⟩

theorem growth_applied :
    0 < -bits (∑ z, (sumMass (fun _ : Fin 2 => fairBit) z) ^ 2) := by
  obtain ⟨C, hC, h⟩ := growth_holds
  obtain ⟨hq, ht, kill, hk, hD, htest⟩ := growth_input
  have : 0 < C := zero_lt_one.trans_le hC
  apply lt_of_lt_of_le _ (h 2 2 hq ht _ kill fairBit 1 (1 / 2) hk hD htest)
  positivity

theorem repetition_applied :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ B : AddSubgroup (ZMod 2), (∀ z, repeatedMass draws 2 z ≤
      (2 : ℝ) ^ (-((1 - C * (2 : ℝ) ^ (-2 / ((2 : ℝ) ^ C * (3 / 2)))) *
        (logSize B + 3 / 2 * ∑ i, collision (draws i) B)))) := by
  obtain ⟨C, hC, h⟩ := repetition_holds
  obtain ⟨hq, hk, kill, hs, _⟩ := sum_input
  exact ⟨C, hC, by simpa using (h 2 2 2 hq hk hk _ kill draws (3 / 2) hs).1⟩

theorem lift_applied : 0 < ((product.map (fun a => (a : ℚ))).rank : ℝ) := by
  obtain ⟨h₀, h₁, hu, hcorr, hagree⟩ := lift_input
  obtain ⟨c, hc, h⟩ := integerLift_holds (3 / 4) h₀ h₁
  exact lt_of_lt_of_le (by positivity) (h _ _ bit bit product (1 / 2) hu hcorr hagree)

theorem duality_applied :
    ∃ C : ℝ, 1 ≤ C ∧ rectangle bit bit (signPairing 1)
      (((2 : ℕ) : ℝ) ^ C * Real.sqrt (bits (Fintype.card (Fin 1 → ZMod 2)) * 1)) := by
  obtain ⟨C, hC, h⟩ := duality_holds
  obtain ⟨hq, kill, hp, hu, h₀, h₁, hb⟩ := duality_input
  exact ⟨C, hC, h 2 hq _ _ kill _ hp bit bit (fun _ => 1) (fun _ => 1) 1 hu hu h₀ h₁
    (fun _ => ⟨fun _ => rfl, fun _ => rfl⟩) hb⟩

theorem mixing_applied :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ B : AddSubgroup (ZMod 2),
      logSize B + ∑ j, collision (draws j) B ≤
        C * ((2 : ℕ) : ℝ) ^ 4 * -bits (∑ z, sumMass draws z ^ 2) := by
  obtain ⟨C, hC, h⟩ := mixing_holds
  obtain ⟨hq, ht, kill, _⟩ := sum_input
  exact ⟨C, hC, (h 2 2 hq ht _ kill draws).2⟩

theorem compression_applied :
    let T (z : Fin 2 → Fin 2) (x : Fin 2 → ZMod 2) : ZMod 2 := ∑ i, (z i).val • x i
    let a := (∑ z, recordEntropy diagonal (fun x y => T z x = T z y)) / ((2 : ℕ) : ℝ) ^ 2
    ∃ (B : (Fin 2 → ZMod 2) → AddSubgroup (ZMod 2)),
      ∑ x, diagonal.mass x * logSize (B x) ≤ (1 + 1) * a := by
  obtain ⟨_, _, h⟩ := compression_holds
  obtain ⟨hq, ht, kill, h₀, h₁, _⟩ := compression_input
  obtain ⟨B, hb, _⟩ := h 2 2 hq ht _ kill diagonal 1 h₀ h₁
  exact ⟨B, hb⟩

end ApproximateDuality.Examples

namespace ApproximateDuality.Dependent

/-- The Bernoulli law with parameter `1/4` on the two-point group `ZMod 2`: mass `1/4` at `1`
and `3/4` at `0`. -/
@[expose] def quarterBit : Law (ZMod 2) where
  mass x := if x = 0 then 3 / 4 else 1 / 4
  nonneg x := by split_ifs <;> norm_num
  total := by
    rw [show ∑ x : ZMod 2, (if x = 0 then (3 : ℝ) / 4 else 1 / 4) = 3 / 4 + 1 / 4 from
      Fin.sum_univ_two _]
    norm_num

/-- **The last two sums can be dependent given a return.** Here `μ z` is the mass of a
difference `X - X'` of two independent draws from `quarterBit`. `J a b` is the probability that
four independent differences sum to zero with the last two equal to `a` and `b`, and `R` is the
probability of the return. The conditional law `J / R` sums to one and has nonzero determinant,
so it is not the product of its marginals. -/
theorem return_last_two_dependent :
    let μ : ZMod 2 → ℝ := fun z => ∑ x, quarterBit.mass x * quarterBit.mass (x - z)
    let J : ZMod 2 → ZMod 2 → ℝ := fun a b => ∑ d₁, ∑ d₂, ∑ d₃, ∑ d₄,
      if d₁ + d₂ + d₃ + d₄ = 0 ∧ d₃ = a ∧ d₄ = b then μ d₁ * μ d₂ * μ d₃ * μ d₄ else 0
    let R : ℝ := ∑ d₁, ∑ d₂, ∑ d₃, ∑ d₄,
      if d₁ + d₂ + d₃ + d₄ = 0 then μ d₁ * μ d₂ * μ d₃ * μ d₄ else 0
    (μ 0 = 5 / 8 ∧ μ 1 = 3 / 8) ∧ (R = 1028 / 2048 ∧ 0 < R) ∧
    (J 0 0 = 425 / 2048 ∧ J 0 1 = 225 / 2048 ∧ J 1 0 = 225 / 2048 ∧ J 1 1 = 153 / 2048) ∧
    (∑ a, ∑ b, J a b / R = 1) ∧
    J 0 0 / R * (J 1 1 / R) - J 0 1 / R * (J 1 0 / R) = (30 / 257) ^ 2 ∧
    ¬ ∀ a b, J a b / R = (∑ b', J a b' / R) * ∑ a', J a' b / R := by
  intro μ J R
  have h2 (f : ZMod 2 → ℝ) : ∑ a, f a = f 0 + f 1 := Fin.sum_univ_two f
  have h0 : μ 0 = 5 / 8 := by norm_num [μ, h2, quarterBit]
  have h1 : μ 1 = 3 / 8 := by norm_num +decide [μ, h2, quarterBit]
  have hR : R = 1028 / 2048 := by norm_num +decide [R, h2, h0, h1]
  have hJ : J 0 0 = 425 / 2048 ∧ J 0 1 = 225 / 2048 ∧ J 1 0 = 225 / 2048 ∧
      J 1 1 = 153 / 2048 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num +decide [J, h2, h0, h1]
  obtain ⟨h00, h01, h10, h11⟩ := hJ
  refine ⟨⟨h0, h1⟩, ⟨hR, by rw [hR]; norm_num⟩, ⟨h00, h01, h10, h11⟩, ?_, ?_, fun h => ?_⟩
  · norm_num [h2, hR, h00, h01, h10, h11]
  · norm_num [hR, h00, h01, h10, h11]
  · have h := h 0 0
    norm_num [h2, hR, h00, h01, h10] at h

end ApproximateDuality.Dependent
