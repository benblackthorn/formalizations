module

public import ADFamiliesProofs
public import ADExamples
import ADSharp

/-! # Non-vacuity witnesses for the family statements

We apply each statement from `ADFamiliesProofs` at concrete data. For `fixed` and `sets`,
the `_verified_input` lemmas supply the inputs for the `_applied` theorems. The empty family
is covered directly in `fixed_verified_input`.

The inputs are the coordinate matching family `unitFamily`, the law `Examples.diagonal`
(uniform on the self-orthogonal pair `{0, 𝟙}` of `F₂²`) and the full binary cube `F₂¹`. -/

public section

namespace ApproximateDuality.FamiliesExamples

/-- Claim `trivial-matching` at the coordinate family of size `2` in dimension `2`, modulo `2`:
the left vectors are distinct and `log 2 ≤ 2 log 2`. -/
theorem trivialMatching_verified_input :
    Function.Injective (unitFamily 2 2) ∧
      bits ((2 : ℕ) : ℝ) ≤ ((2 : ℕ) : ℝ) * bits ((2 : ℕ) : ℝ) :=
  Families.trivialMatching_verified 2 2 2 le_rfl one_le_two (unitFamily 2 2) (coUnitFamily 2 2)
    (unitFamily_matching le_rfl 2)

/-- Claim `matching-crossover` at `m = 2`, `C = 1` and `d = 5`, the first dimension above the
crossover `2^2 / (log 2)^2 = 4`: here `2 √5 < 5`. -/
theorem matchingCrossover_verified_input :
    ((2 : ℕ) : ℝ) ^ (1 : ℝ) * Real.sqrt ((5 : ℕ) : ℝ) < ((5 : ℕ) : ℝ) * bits ((2 : ℕ) : ℝ) :=
  Families.matchingCrossover_verified 2 5 1 le_rfl (by
    norm_num [bits_two, Real.rpow_two])

/-- Claim `points` with both laws `Examples.diagonal`, uniform on `{0, 𝟙} ⊆ F₂²`. The point `0`
is most likely on both sides and keeps mass at least `2^(-2)`. At `h = 3 ≥ 2` the point bound
gives loss `√6`. The bias is one since `𝟙 · 𝟙 = 0` in `F₂`, and the supports give a constant
inner product with no loss. -/
theorem points_verified_input :
    ((2 : ℝ) ^ (-((2 : ℕ) : ℝ)) ≤ Examples.diagonal.mass 0 ∧
      (2 : ℝ) ^ (-((2 : ℕ) : ℝ)) ≤ Examples.diagonal.mass 0) ∧
    rectangle Examples.diagonal Examples.diagonal dot (Real.sqrt (((2 : ℕ) : ℝ) * 3)) ∧
    ((∃ c : ZMod 2, ∀ x y, 0 < Examples.diagonal.mass x → 0 < Examples.diagonal.mass y →
        dot x y = c) ∧ rectangle Examples.diagonal Examples.diagonal dot 0) := by
  have h10 : (fun _ : Fin 2 => (1 : ZMod 2)) ≠ 0 := fun he => one_ne_zero (congrFun he 0)
  have hd (x : Fin 2 → ZMod 2) : Examples.diagonal.mass x =
      (if (fun _ => 0) = x then 1 / 2 else 0) + (if (fun _ => 1) = x then 1 / 2 else 0) := by
    simp only [Examples.diagonal, Law.map, pmass, sum_zmod_two, fairBit_mass]
  have hmax : ∀ x', Examples.diagonal.mass x' ≤ Examples.diagonal.mass 0 := by
    intro x'
    rw [hd, hd, ite_eq_left (show (fun _ : Fin 2 => (0 : ZMod 2)) = 0 from rfl),
      ite_eq_right h10]
    split_ifs with h0 h1
    · exact absurd (h1.trans h0.symm) h10
    all_goals norm_num
  have hsupp (x : Fin 2 → ZMod 2) (hx : Examples.diagonal.mass x ≠ 0) :
      ∃ a : ZMod 2, (fun _ => a) = x := by
    rw [hd] at hx
    split_ifs at hx
    · exact ⟨0, ‹_›⟩
    · exact ⟨0, ‹_›⟩
    · exact ⟨1, ‹_›⟩
    · norm_num at hx
  have hdot : ∀ a b : ZMod 2, dot (fun _ : Fin 2 => a) (fun _ => b) = 0 := by decide
  have hbias : 1 ≤ |∑ x, ∑ y, Examples.diagonal.mass x * Examples.diagonal.mass y *
      (if dot x y = 0 then 1 else -1)| := by
    have key (x y : Fin 2 → ZMod 2) : Examples.diagonal.mass x * Examples.diagonal.mass y *
        (if dot x y = 0 then 1 else -1) = Examples.diagonal.mass x * Examples.diagonal.mass y := by
      by_cases hx : Examples.diagonal.mass x = 0
      · simp [hx]
      by_cases hy : Examples.diagonal.mass y = 0
      · simp [hy]
      obtain ⟨a, rfl⟩ := hsupp x hx
      obtain ⟨b, rfl⟩ := hsupp y hy
      rw [ite_eq_left (hdot a b), mul_one]
    simp_rw [key]
    rw [← Finset.sum_mul_sum, Examples.diagonal.total, one_mul, abs_one]
  exact ⟨(Families.points_verified 2 Examples.diagonal Examples.diagonal).1.2.2.1 0 0 hmax hmax,
    (Families.points_verified 2 Examples.diagonal Examples.diagonal).1.2.2.2 3 (by norm_num),
    (Families.points_verified 2 Examples.diagonal Examples.diagonal).2 hbias⟩

/-- Claim `fixed`. The empty list of length `0` modulo `2` in dimension `2` is a matching
family within the bound `2^(2^1 √2)`. The fixed-modulus clause has all of its
ordinary hypotheses at `m = 2`, `d = N = 2` with the coordinate family. The moving-modulus
clause has them at `ε = 1/4` and, for every `δ > 0`, at `m = 2` with the coordinate family in
some dimension `d ≥ 1` with `2 ≤ d^δ`. -/
theorem fixed_verified_input :
    ((∀ i j : Fin 0, dot ((Fin.elim0 : Fin 0 → Fin 2 → ZMod 2) i)
        ((Fin.elim0 : Fin 0 → Fin 2 → ZMod 2) j) = 0 ↔ i = j) ∧
      ((0 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (((2 : ℕ) : ℝ) ^ (1 : ℝ) * Real.sqrt ((2 : ℕ) : ℝ))) ∧
    (2 ≤ (2 : ℕ) ∧ 1 ≤ (2 : ℕ) ∧
      ∀ i j, dot (unitFamily 2 2 i) (coUnitFamily 2 2 j) = 0 ↔ i = j) ∧
    (0 < (1 / 4 : ℝ) ∧ ∀ δ : ℝ, 0 < δ → ∃ d : ℕ, 2 ≤ (2 : ℕ) ∧ 1 ≤ d ∧
      ((2 : ℕ) : ℝ) ≤ (d : ℝ) ^ δ ∧ 1 ≤ d ∧
      ∀ i j, dot (unitFamily 2 d i) (coUnitFamily 2 d j) = 0 ↔ i = j) :=
  ⟨Families.fixed_verified.1 2 2 1 Fin.elim0 Fin.elim0, Examples.matching_example.2,
    by norm_num, fun _ hδ => (matching_moving_witness hδ).imp fun _ h =>
      ⟨le_rfl, h.1, h.2.1, h.1, h.2.2⟩⟩

/-- The binary coordinate family has log size one in dimension two. For `ε = 1/4`,
choose a dimension in the range of the theorem's `δ` and bound its log size by `d^(3/4)`. -/
theorem fixed_applied :
    (∃ A : ℝ, 0 < A ∧ 1 ≤ A * Real.sqrt 2) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∃ d : ℕ, 1 ≤ d ∧ 2 ≤ (d : ℝ) ^ δ ∧ bits d ≤ (d : ℝ) ^ (3 / 4 : ℝ) := by
  obtain ⟨_, ⟨hm, hN, hmatch⟩, hε, family⟩ := fixed_verified_input
  obtain ⟨A, hA, hfixed⟩ := Families.fixed_verified.2.1 2 hm
  obtain ⟨δ, hδ, hmoving⟩ := Families.fixed_verified.2.2 (1 / 4) hε
  obtain ⟨d, hm', hd, hrange, hN', hmatch'⟩ := family δ hδ
  refine ⟨⟨A, hA, ?_⟩, δ, hδ, d, hd, ?_, ?_⟩
  · simpa only [Nat.cast_ofNat, bits_two] using
      hfixed 2 2 hN (unitFamily 2 2) (coUnitFamily 2 2) hmatch
  · simpa only [Nat.cast_ofNat] using hrange
  · simpa only [show (1 / 2 + 1 / 4 : ℝ) = 3 / 4 by norm_num] using
      hmoving 2 d d hm' hd hrange hN' (unitFamily 2 d) (coUnitFamily 2 d) hmatch'

/-- Claim `sets`: all ordinary hypotheses hold for `n = 1`, `S = T = F₂¹`
and `h = 1`, where the relative bias is exactly `2/4 = 2^(-1)`. -/
theorem sets_verified_input :
    1 ≤ (1 : ℕ) ∧ (Finset.univ : Finset (Fin 1 → ZMod 2)).Nonempty ∧
    (Finset.univ : Finset (Fin 1 → ZMod 2)).Nonempty ∧ (0 : ℝ) ≤ 1 ∧
    (2 : ℝ) ^ (-(1 : ℝ)) ≤
      |∑ x ∈ (Finset.univ : Finset (Fin 1 → ZMod 2)),
          ∑ y ∈ (Finset.univ : Finset (Fin 1 → ZMod 2)), (if dot x y = 0 then (1 : ℝ) else -1)| /
        ((Finset.univ : Finset (Fin 1 → ZMod 2)).card *
          (Finset.univ : Finset (Fin 1 → ZMod 2)).card) := by
  refine ⟨le_rfl, Finset.univ_nonempty, Finset.univ_nonempty, zero_le_one, ?_⟩
  norm_num [Examples.sum_bit, dot, Real.rpow_neg_one]

open Classical in
/-- The unit cube on either side retains a positive proportion. -/
theorem sets_applied :
    ∃ (H K : AddSubgroup (Fin 1 → ZMod 2)) (x y : Fin 1 → ZMod 2),
      0 < ((Finset.univ.filter (fun z => z - x ∈ H)).card : ℝ) ∧
      0 < ((Finset.univ.filter (fun z => z - y ∈ K)).card : ℝ) ∧
      (∀ z w, z - x ∈ H → w - y ∈ K → dot z w = dot x y) := by
  obtain ⟨C, _, h⟩ := Families.sets_verified
  obtain ⟨hn, hs, ht, h₀, hb⟩ := sets_verified_input
  obtain ⟨H, K, x, y, hx, hy, he⟩ := h 1 _ _ 1 hn hs ht h₀ hb
  have hcard : 0 < ((Finset.univ : Finset (Fin 1 → ZMod 2)).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hs
  exact ⟨H, K, x, y, (div_pos_iff_of_pos_right hcard).mp
    (lt_of_lt_of_le (by positivity) hx), (div_pos_iff_of_pos_right hcard).mp
    (lt_of_lt_of_le (by positivity) hy), he⟩

end ApproximateDuality.FamiliesExamples
