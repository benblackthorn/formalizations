module

public import ConductorDescent.SmallNorm.Fourteen
import ConductorDescent.SmallNorm.PowerMultiplicity
import ConductorDescent.SmallNorm.LagProduct
import ConductorDescent.Interval.PowerImages

/-!
# The pentagon and three seven-cycles at order twelve

Modulo the thirty-fifth roots the nonbase part is even with at most
ten terms. Only the empty part is possible. After seventh powers the
pentagon contains one of each fifth root. The three other cycles are
constant, and their product precludes just one nonidentity label.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary ConductorDescent.Interval

variable {k : ℕ} {X : Multiset ℂ}

private theorem base_counts (h : LengthCycles k (fun q => q = 5 ∨ q = 7) X) :
    ∃ a b c d : ℕ, X.card = 5 * a + 7 * b ∧ c ≤ a ∧ d ≤ b ∧
      powerCount 35 1 X = 5 * c + 7 * d := by
  induction h with
  | nil => exact ⟨0, 0, 0, 0, by simp [powerCount]⟩
  | cons r z rp _ _ ok _ ih =>
    obtain ⟨a, b, c, d, len, lc, ld, count⟩ := ih
    rw [Multiset.card_add, card_cycleBag, powerCount_add]
    rcases ok with rfl | rfl
    · rw [count_full rp (by decide)]
      split
      · exact ⟨a + 1, b, c + 1, d, by omega⟩
      exact ⟨a + 1, b, c, d, by omega⟩
    rw [count_full rp (by decide)]
    split
    · exact ⟨a, b + 1, c, d + 1, by omega⟩
    exact ⟨a, b + 1, c, d, by omega⟩

theorem twelve_base (h : LengthCycles k (fun q => q = 5 ∨ q = 7) X) (len : X.card = 26)
    (many : 16 ≤ powerCount 35 1 X) (even : powerCount 35 1 X % 2 = 0) :
    powerCount 35 1 X = 26 := by
  obtain ⟨a, b, c, d, size, lc, ld, count⟩ := base_counts h
  have : a = 1 ∧ b = 3 := by omega
  rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl <;> omega

private theorem labels (hk : 0 < k) (h : LengthCycles k (fun q => q = 5 ∨ q = 7) X)
    (legal : AllLetters 35 X) :
    ∃ a b v : ℕ, X.card = 5 * a + 7 * b ∧ powerCount 7 1 X = a + 7 * v ∧
      v ≤ b ∧ (v = b → X.prod ^ 7 = 1) ∧ (v + 1 = b → X.prod ^ 7 ≠ 1) := by
  induction h with
  | nil => exact ⟨0, 0, 0, by simp [powerCount]⟩
  | cons r z rp _ hz ok _ ih =>
    have center : z ∈ cycleBag r z := by
      rw [← recover_puncture rp]
      exact Multiset.mem_cons_self _ _
    have root : z ^ 35 = 1 := legal z (Multiset.mem_add.mpr (.inl center))
    obtain ⟨a, b, v, len, count, le, all, one⟩ :=
      ih (fun w hw => legal w (Multiset.mem_add.mpr (.inr hw)))
    rw [Multiset.card_add, card_cycleBag, powerCount_add, Multiset.prod_add, mul_pow]
    rcases ok with rfl | rfl
    · rw [count_coprime hk hz rp (by decide), odd_cycle_product (by decide : Odd 5),
        ← pow_mul, ← pow_mul, root, one_pow, ite_eq_left rfl, one_mul]
      exact ⟨a + 1, b, v, by omega, by omega, le, all, one⟩
    rw [count_full rp (dvd_refl 7), odd_cycle_product (by decide : Odd 7)]
    by_cases e : z ^ 7 = 1
    · rw [ite_eq_left e, e, one_pow, one_mul]
      exact ⟨a, b + 1, v + 1, by omega, by omega, by omega,
        fun eq => all (by omega), fun eq => one (by omega)⟩
    rw [ite_eq_right e]
    refine ⟨a, b + 1, v, by omega, by omega, by omega, by omega, ?_⟩
    intro eq
    rw [all (by omega), mul_one]
    exact fun power => e (coprime_roots (by decide : Nat.Coprime 5 7)
      (by rw [← pow_mul]; exact root) power)

/-- The corrections rule out zero base seven-cycles. Telescoping rules
out exactly two. -/
theorem twelve_counts (hk : 0 < k) (h : LengthCycles k (fun q => q = 5 ∨ q = 7) X)
    (len : X.card = 26) (base : powerCount 35 1 X = 26) (prod : X.prod = 1)
    (two : 2 ≤ powerCount 7 1 X) : powerCount 7 1 X = 8 ∨ powerCount 7 1 X = 22 := by
  have legal : AllLetters 35 X := by
    have count : powerCount 35 1 X = (X.map (· ^ 35)).card := by
      rw [base, Multiset.card_map, len]
    exact fun z hz => (Multiset.count_eq_card.mp count _ (Multiset.mem_map_of_mem _ hz)).symm
  obtain ⟨a, b, v, size, count, le, _, one⟩ := labels hk h legal
  have : v + 1 ≠ b := fun e => one e (by rw [prod, one_pow])
  have : a = 1 ∧ b = 3 := by omega
  omega

end ConductorDescent.SmallNorm
