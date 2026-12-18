module

public import ConductorDescent.Boundary.Splitting

/-!
# Keeping track of selected cycle lengths

Separate a given decomposition on occurrences into those cycles
having a specified length and all remaining cycles. This says nothing
about uniqueness of the decomposition.
-/

public section

namespace ConductorDescent

open Boundary

/-- A prime-cycle decomposition in which each length satisfies P. -/
inductive LengthCycles (k : ℕ) (P : ℕ → Prop) : Multiset ℂ → Prop where
  | nil : LengthCycles k P 0
  | cons (q : ℕ) (a : ℂ) (hq : q.Prime) (hd : q ∣ k) (ha : IsLetter k a) (hp : P q)
      {Y : Multiset ℂ} (tail : LengthCycles k P Y) : LengthCycles k P (cycleBag q a + Y)

variable {k p : ℕ} {P : ℕ → Prop} {X : Multiset ℂ}

/-- The two parts may be empty. -/
theorem separate_cycles (h : Cycles k X) (P : ℕ → Prop) :
    ∃ Y Z, X = Y + Z ∧ LengthCycles k P Y ∧ LengthCycles k (fun q => ¬ P q) Z := by
  induction h with
  | nil => exact ⟨0, 0, by simp, .nil, .nil⟩
  | cons q a hq hd ha _ ih =>
    obtain ⟨Y, Z, he, hy, hz⟩ := ih
    by_cases hp : P q
    · exact ⟨_, _, by rw [he, add_assoc], .cons q a hq hd ha hp hy, hz⟩
    exact ⟨_, _, by rw [he, add_left_comm], hy, .cons q a hq hd ha hp hz⟩

namespace LengthCycles

/-- Forget the constraint on lengths. -/
theorem cycles (h : LengthCycles k P X) : Cycles k X := by
  induction h with
  | nil => exact .nil
  | cons q a hp hd ha _ _ ih => exact .cons q a hp hd ha ih

/-- When all cycles have the same length it divides the size of the list. -/
theorem divides (h : LengthCycles k (· = p) X) : p ∣ X.card := by
  induction h with
  | nil => simp
  | cons q a _ _ _ hp _ ih =>
    rw [Multiset.card_add, card_cycleBag, hp]
    exact dvd_add (dvd_refl _) ih

/-- The first two alternatives can be distinguished by the length alone. -/
theorem empty_or_large (h : LengthCycles k P X)
    (hl : ∀ q : ℕ, q.Prime → q ∣ k → P q → p ≤ q) :
    X = 0 ∨ p ≤ X.card := by
  cases h with
  | nil => exact Or.inl rfl
  | cons q a hq hd _ hp _ =>
    rw [Multiset.card_add, card_cycleBag]
    exact Or.inr ((hl q hq hd hp).trans (Nat.le_add_right _ _))

/-- A nonempty part shorter than two allowed cycles is a single cycle. -/
theorem at_most_one (h : LengthCycles k P X)
    (hl : ∀ q : ℕ, q.Prime → q ∣ k → P q → p ≤ q) (hs : X.card < 2 * p) :
    X = 0 ∨ ∃ q a, q.Prime ∧ q ∣ k ∧ IsLetter k a ∧ P q ∧ X = cycleBag q a := by
  cases h with
  | nil => exact Or.inl rfl
  | cons q a hq hd ha hp hY =>
    rw [Multiset.card_add, card_cycleBag] at hs
    have := hl q hq hd hp
    rcases hY.empty_or_large hl with he | hh
    · exact Or.inr ⟨q, a, hq, hd, ha, hp, by rw [he, add_zero]⟩
    omega

/-- Powering an entire cycle by an exponent coprime to its length
preserves vanishing of the sum. -/
theorem powered (h : LengthCycles k P X) {u : ℕ}
    (hu : ∀ q : ℕ, q.Prime → q ∣ k → P q → u.Coprime q) :
    (X.map (· ^ u)).sum = 0 := by
  induction h with
  | nil => simp
  | cons q a hq hd _ hp _ ih =>
    rw [Multiset.map_add, Multiset.sum_add, ih, add_zero]
    unfold cycleBag rowBag
    rw [Multiset.map_map]
    change (∑ i : Fin q, (a * root q ^ i.val) ^ u) = 0
    simp only [mul_pow, pow_right_comm (root q) _ u]
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range]
    have h := (root_primitive q hq.ne_zero).pow_of_coprime u (hu q hq hd hp)
    rw [h.geom_sum_eq_zero hq.one_lt, mul_zero]

end LengthCycles

end ConductorDescent
