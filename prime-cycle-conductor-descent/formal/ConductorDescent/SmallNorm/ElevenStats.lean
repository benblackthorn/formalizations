module

public import ConductorDescent.Interval.LagCounts
import ConductorDescent.SmallNorm.Projection
import ConductorDescent.SmallNorm.PowerMultiplicity
import ConductorDescent.SmallNorm.FiveLengths

/-!
# Counting the cycles that compete with an eleven-cycle

At a fixed lag, consider two sets of crossings, each contributing at
most one term per prime cycle. Keep their bounds and the counts of
sevens and elevens for the same decomposition. The count of eleventh
roots detects a base eleven-cycle when there is at most one eleven.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary ConductorDescent.Interval Finset

variable {k : ℕ} {X : Multiset ℂ} {I : Type*}

private theorem hits (P : Finset I) (f : I → ℂ)
    (one : ∀ r : ℕ, r.Prime → ∀ a : ℂ, (P.filter fun x => f x ∈ cycleBag r a).card ≤ 1)
    {r : ℕ} (rp : r.Prime) (z : ℂ) {c : ℕ} (cap : (P.filter fun x => f x ∈ X).card ≤ c) :
    (P.filter fun x => f x ∈ cycleBag r z + X).card ≤ c + 1 := by
  classical
  simp only [Multiset.mem_add, filter_or]
  rw [add_comm]
  exact (card_union_le _ _).trans (Nat.add_le_add (one r rp z) cap)

private theorem statistics (ho : Odd k) (least : 5 = k.minFac) (split : Cycles k X)
    (P Q : Finset I) (f : I → ℂ)
    (l : ∀ r : ℕ, r.Prime → ∀ a : ℂ, (P.filter fun x => f x ∈ cycleBag r a).card ≤ 1)
    (s : ∀ r : ℕ, r.Prime → ∀ a : ℂ, (Q.filter fun x => f x ∈ cycleBag r a).card ≤ 1) :
    ∃ c u v : ℕ, ∃ Y, Cycles k Y ∧ X.card = 7 * u + 11 * v + Y.card ∧
      5 * c + 6 * v ≤ X.card ∧ c % 2 = X.card % 2 ∧
      (P.filter fun x => f x ∈ X).card ≤ c ∧ (Q.filter fun x => f x ∈ X).card ≤ c ∧
      powerCount 7 1 X ≤ c + 7 * u ∧ powerCount 11 1 X ≤ c + 11 * v ∧
      (v = 0 → (X.map (· ^ 11)).sum = 0) ∧
      (v ≤ 1 → c < powerCount 11 1 X → (X.map (· ^ 11)).sum = 11) := by
  induction split with
  | nil => exact ⟨0, 0, 0, 0, .nil, by simp [powerCount]⟩
  | @cons r a rp rd ha Z _ ih =>
    obtain ⟨c, u, v, Y, rem, len, cost, parity, left, right, seven, eleven, zero, base⟩ := ih
    obtain ⟨i, odd⟩ := ho.of_dvd_nat rd
    have := Nat.minFac_le_of_dvd rp.two_le rd
    have h₇ : Nat.Prime 7 := by decide
    have h₁₁ : Nat.Prime 11 := by decide
    rw [Multiset.card_add, card_cycleBag, powerCount_add, powerCount_add,
      Multiset.map_add, Multiset.sum_add]
    by_cases e : r = 11
    · subst e
      have cap := powerCount_le 11 1 (cycleBag 11 a)
      rw [card_cycleBag] at cap
      have := powerCount_other ho.pos.ne' h₇ h₁₁ (by decide) 1 ha
      refine ⟨c + 1, u, v + 1, Y, rem, by omega, by omega, by omega, hits P f l rp _ left,
        hits Q f s rp _ right, by omega, by omega, by omega, ?_⟩
      intro few many
      have unit : a ^ 11 = 1 := by
        rw [count_full h₁₁ (dvd_refl _)] at many
        by_contra ne
        rw [ite_eq_right ne] at many
        omega
      rw [zero (by omega), collapse h₁₁, unit, add_zero, mul_one]
      norm_num
    have := powerCount_other ho.pos.ne' h₁₁ rp e 1 ha
    have vanish := off_block rp rd ha ((Nat.coprime_primes h₁₁ rp).mpr (Ne.symm e))
    rw [vanish, zero_add]
    have last (few : v ≤ 1) (many : c + 1 < powerCount 11 1 (cycleBag r a) +
        powerCount 11 1 Z) := base few (by omega)
    by_cases e' : r = 7
    · subst e'
      have cap := powerCount_le 7 1 (cycleBag 7 a)
      rw [card_cycleBag] at cap
      exact ⟨c + 1, u + 1, v, Y, rem, by omega, by omega, by omega, hits P f l rp _ left,
        hits Q f s rp _ right, by omega, by omega, zero, last⟩
    have := powerCount_other ho.pos.ne' h₇ rp e' 1 ha
    exact ⟨c + 1, u, v, _, Cycles.cons r a rp rd ha rem,
      by rw [Multiset.card_add, card_cycleBag]; omega, by omega, by omega, hits P f l rp _ left,
      hits Q f s rp _ right, by omega, by omega, zero, last⟩

/-- The two crossing bounds force exactly one base eleven-cycle in a
corrected list of length thirty-eight. -/
theorem eleven_projection (ho : Odd k) (least : 5 = k.minFac) (split : Cycles k X)
    (len : X.card = 38) (P Q : Finset I) (f : I → ℂ)
    (l : ∀ r : ℕ, r.Prime → ∀ a : ℂ, (P.filter fun x => f x ∈ cycleBag r a).card ≤ 1)
    (s : ∀ r : ℕ, r.Prime → ∀ a : ℂ, (Q.filter fun x => f x ∈ cycleBag r a).card ≤ 1)
    (seven : 9 ≤ powerCount 7 1 X + (P.filter fun x => f x ∈ X).card)
    (eleven : 13 ≤ powerCount 11 1 X + (Q.filter fun x => f x ∈ X).card) :
    (X.map (· ^ 11)).sum = 11 := by
  obtain ⟨c, u, v, Y, rem, size, cost, parity, left, right, cap, _, _, base⟩ :=
    statistics ho least split P Q f l s
  have low : c ≤ 6 := by omega
  refine base ?_ (by omega)
  by_contra! many
  have : c ≤ 4 := by omega
  have : 1 ≤ u := by omega
  have : v = 2 := by omega
  have : u = 1 ∨ u = 2 := by omega
  have options : Y.card = 9 ∨ Y.card = 2 := by omega
  obtain ⟨r, a, rp, rd, _, eq⟩ := rem.one_if_short (by omega) (by omega)
  rw [eq, card_cycleBag] at options
  have := Nat.minFac_le_of_dvd rp.two_le rd
  have := prime_to_sixteen rp (by omega) (by omega)
  omega

end ConductorDescent.SmallNorm
