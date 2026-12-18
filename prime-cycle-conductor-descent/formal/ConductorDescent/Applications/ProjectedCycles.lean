module

public import ConductorDescent.Boundary.Splitting
import Mathlib.Analysis.Complex.Basic

/-!
# Raising every letter to a prime exponent

Taking q-th powers collapses each q-cycle to repeated copies of one letter.
The norm of the projected sum is at most q times the number of these
cycles. A nonempty remainder contains at least one other prime cycle.
-/

public section

namespace ConductorDescent

open Boundary

variable {p q r k : ℕ} {a : ℂ}

private theorem cycle_collapse (hq : q.Prime) (ha : ‖a‖ = 1) :
    ‖((cycleBag q a).map (· ^ q)).sum‖ = (q : ℝ) := by
  unfold cycleBag rowBag
  rw [Multiset.map_map]
  change ‖∑ i : Fin q, (a * root q ^ i.val) ^ q‖ = _
  simp only [fun i => cycle_entry_power q a i hq.pos, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, norm_mul, Complex.norm_natCast,
    norm_pow, ha, one_pow, mul_one]

private theorem cycle_retained (hq : q.Prime) (hr : r.Prime) (hd : q ≠ r) (a : ℂ) :
    ((cycleBag r a).map (· ^ q)).sum = 0 := by
  unfold cycleBag rowBag
  rw [Multiset.map_map]
  change (∑ i : Fin r, (a * root r ^ i.val) ^ q) = 0
  simp only [mul_pow, pow_right_comm (root r) _ q]
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range]
  have h := (root_primitive r hr.ne_zero).pow_of_coprime q ((Nat.coprime_primes hq hr).mpr hd)
  rw [h.geom_sum_eq_zero hr.one_lt, mul_zero]

/-- The remaining length after the q-cycles are removed is either zero
or at least the lower bound on the prime factors. -/
theorem projected_bound (hk : 0 < k) (hb : ∀ r : ℕ, r.Prime → r ∣ k → p ≤ r)
    (hq : q.Prime) {X : Multiset ℂ} (hc : Cycles k X) :
    ∃ d : ℕ, (q * d = X.card ∨ q * d + p ≤ X.card) ∧
      ‖(X.map (· ^ q)).sum‖ ≤ (q : ℝ) * d := by
  induction hc with
  | nil => exact ⟨0, by simp⟩
  | @cons r a hr hd ha Y _ ih =>
    obtain ⟨d, hl, hu⟩ := ih
    rw [Multiset.card_add, card_cycleBag, Multiset.map_add, Multiset.sum_add]
    by_cases he : q = r
    · subst r
      refine ⟨d + 1, by rw [Nat.mul_add, Nat.mul_one]; omega, (norm_add_le _ _).trans ?_⟩
      rw [cycle_collapse hq (Complex.norm_eq_one_of_pow_eq_one ha hk.ne'), Nat.cast_add,
        Nat.cast_one, mul_add, mul_one, add_comm]
      exact add_le_add_left hu _
    have := hb r hr hd
    refine ⟨d, Or.inr (by omega), ?_⟩
    rw [cycle_retained hq hr he, zero_add]
    exact hu

end ConductorDescent
