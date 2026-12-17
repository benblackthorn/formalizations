module

public import ADGrowthProofs
public import ADExamples
public import ADProduct
import ADLog

/-! # Non-vacuity of the growth statements

We apply each statement on the two-point group `ZMod 2`. The shared inputs come from
`ADExamples`: the list `Examples.draws` of a fair bit and the point mass at `1` (with `t = 2`
draws, scale `s = 3/2` and `N = 2` copies), and the Bernoulli law `Dependent.quarterBit` with
mass `1/4 = 1/(2s)` at `1` for `s = 2`.

At `ε = 1/2`, `accuracy` gives at least half a bit of min-entropy for `Examples.draws`
after `t = 3 · 2^⌈C⌉` repetitions, with `C` from the theorem. -/

public section
noncomputable section

namespace ApproximateDuality.GrowthExamples

/-- `oneBit` at `s = 2` for the Bernoulli law `quarterBit`, whose mass at `1` is `1/4`. -/
theorem oneBit_verified_input :
    (⨅ B : AddSubgroup (ZMod 2),
        (logSize B + 2 * ∑ _i : Fin 1, collision Dependent.quarterBit B)) = 1 ∧
    (1 - 1 / 2 + 1 / (2 * 2 ^ 2) : ℝ) ^ (2 : ℝ) ≤ Real.exp (-3 / 4) ∧
    Real.exp (-3 / 4) < 1 / 2 ∧
    1 / 2 ≤ -bits (1 - 1 / 2) ∧ -bits (1 - 1 / 2) ≤ 2 / 2 ∧
    (∀ t : ℕ,
      repeatedMass (fun _ : Fin 1 => Dependent.quarterBit) t 0 -
          repeatedMass (fun _ : Fin 1 => Dependent.quarterBit) t 1 = (1 - 1 / 2) ^ t ∧
      (⨅ B : AddSubgroup (ZMod 2),
          (logSize B + 2 * ∑ _i : Fin 1, collision Dependent.quarterBit B)) -
          -bits (⨆ z, repeatedMass (fun _ : Fin 1 => Dependent.quarterBit) t z) =
        bits (1 + (1 - 1 / 2) ^ t) ∧
      ∀ ε : ℝ, 0 < ε →
        (1 - ε) * (⨅ B : AddSubgroup (ZMod 2),
            (logSize B + 2 * ∑ _i : Fin 1, collision Dependent.quarterBit B)) ≤
          -bits (⨆ z, repeatedMass (fun _ : Fin 1 => Dependent.quarterBit) t z) →
        2 * bits (1 / ε) / 2 ≤ t) :=
  Growth.oneBit_verified 2 le_rfl (fun _ => Dependent.quarterBit)
    (by norm_num [Dependent.quarterBit])

/-- The ordinary hypotheses of `accuracy` hold together for every value of the constant `C`:
`q = 2 ≥ 2`, `k = 2 ≥ 1`, `2x = 0` on `F = ZMod 2`, `s = 3/2 ≥ 1`, `0 < ε = 1/2 < 1`, and the
length `t = 3 · 2^⌈C⌉` is at least `q^C s log(2/ε) = 3 · 2^C`. The list is `Examples.draws`. -/
theorem accuracy_verified_input : ∀ C : ℝ,
    2 ≤ (2 : ℕ) ∧ 1 ≤ (2 : ℕ) ∧ (∀ x : ZMod 2, (2 : ℕ) • x = 0) ∧
    1 ≤ (3 / 2 : ℝ) ∧ 0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 ∧
    ((2 : ℕ) : ℝ) ^ C * (3 / 2) * bits (2 / (1 / 2)) ≤ ((3 * 2 ^ ⌈C⌉₊ : ℕ) : ℝ) := by
  intro C
  refine ⟨Examples.sum_example.2.2.1, Examples.sum_example.2.2.2.1,
    Examples.sum_example.2.2.2.2.1, Examples.sum_example.2.2.2.2.2.1, by norm_num, by norm_num, ?_⟩
  have h4 : bits (2 / (1 / 2)) = 2 := by
    rw [show (2 / (1 / 2) : ℝ) = 2 ^ (2 : ℕ) by norm_num, bits_two_pow]
    norm_num
  have hC : (2 : ℝ) ^ C ≤ (2 : ℝ) ^ ⌈C⌉₊ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.le_ceil C)
  rw [h4]
  push_cast
  linarith

/-- The fair bit and the fixed bit reach at least half a bit of min-entropy at the stated length. -/
theorem accuracy_applied :
    ∃ C : ℝ, 1 ≤ C ∧ 1 / 2 ≤ -bits (⨆ z, repeatedMass Examples.draws (3 * 2 ^ ⌈C⌉₊) z) := by
  obtain ⟨C, hC, h⟩ := Growth.accuracy_verified
  obtain ⟨hq, hk, kill, hs, hε, hε1, ht⟩ := accuracy_verified_input C
  refine ⟨C, hC, le_trans ?_ (h 2 2 _ hq hk (ZMod 2) kill Examples.draws (3 / 2) (1 / 2)
    hs hε hε1 ht)⟩
  have hcost : 1 ≤ ⨅ B : AddSubgroup (ZMod 2),
      (logSize B + 3 / 2 * ∑ i, collision (Examples.draws i) B) := by
    refine le_ciInf fun B => ?_
    have h0 := collision_nonneg (Examples.draws 0) B
    have h1 := collision_nonneg (Examples.draws 1) B
    rw [Fin.sum_univ_two]
    by_cases hb : B = ⊥
    · obtain ⟨_, _, _, _, _, _, hfair⟩ := Examples.growth_example
      have hf := hfair B (by rw [hb, Tuple.logSize_bot]; norm_num)
      rw [show Examples.draws 0 = fairBit by simp [Examples.draws]]
      linarith [logSize_nonneg B]
    · have hn : 2 ≤ Nat.card B := B.one_lt_card_iff_ne_bot.mpr hb
      have hlog : 1 ≤ logSize B := one_le_bits (by exact_mod_cast hn)
      linarith
  linarith

/-- `mixLower` for the two different summands `Examples.draws` and the full subgroup. -/
theorem mixLower_verified_input :
    -bits (∑ z, (sumMass Examples.draws z) ^ 2) ≤
      logSize (⊤ : AddSubgroup (ZMod 2)) + ∑ j, collision (Examples.draws j) ⊤ :=
  Growth.mixLower_verified (ZMod 2) 2 Examples.draws ⊤

/-- `rateOrder` for the list `Examples.draws` repeated `t = 2` times. -/
theorem rateOrder_verified_input :
    -bits (⨆ z, repeatedMass Examples.draws 2 z) ≤
      -bits (∑ z, (repeatedMass Examples.draws 2 z) ^ 2) :=
  Growth.rateOrder_verified (ZMod 2) 2 Examples.draws 2

/-- `rateUpper` for the list `Examples.draws` repeated `t = 2` times. -/
theorem rateUpper_verified_input :
    -bits (∑ z, (repeatedMass Examples.draws 2 z) ^ 2) ≤
      ⨅ B : AddSubgroup (ZMod 2),
        (logSize B + ((2 : ℕ) : ℝ) * ∑ i, collision (Examples.draws i) B) :=
  Growth.rateUpper_verified (ZMod 2) 2 Examples.draws 2

/-- `products` for the list `Examples.draws` at scale `s = 3/2`, with `N = 2` independent copies
given by `piLaw`. -/
theorem products_verified_input :
    (⨅ B : AddSubgroup (Fin 2 → ZMod 2),
        (logSize B + 3 / 2 * ∑ i, collision (piLaw (Examples.draws i) 2) B)) =
      ((2 : ℕ) : ℝ) * ⨅ B : AddSubgroup (ZMod 2),
        (logSize B + 3 / 2 * ∑ i, collision (Examples.draws i) B) :=
  Growth.products_verified (ZMod 2) 2 Examples.draws (3 / 2) Examples.sum_example.2.2.2.2.2.1 2
    (fun i => piLaw (Examples.draws i) 2) fun i x => piLaw_mass (Examples.draws i) 2 x

end ApproximateDuality.GrowthExamples
