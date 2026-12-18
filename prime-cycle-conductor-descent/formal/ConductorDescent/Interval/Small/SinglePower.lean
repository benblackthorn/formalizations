module

public import ConductorDescent.Interval.Small.SingleRows
import ConductorDescent.SmallNorm.SingleTail
import ConductorDescent.Interval.AssemblyBags
import Mathlib.Tactic.LinearCombination

/-!
# Projecting the long cycle of a positive row
-/

public section

namespace ConductorDescent.Interval.Small

open Boundary SmallNorm Finset Strict Time
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ}

private theorem forbidden (ko : Odd k) (qp : q.Prime) {a : ℂ} (ha : a ∈ roots k)
    (eq : (1 + (q : ℂ) * a) * star (1 + (q : ℂ) * a) + 1 =
      2 + (q : ℂ) * q) : False := by
  have unit : a * star a = 1 := by
    rw [star_eq_inv ko.pos.ne' ha, mul_inv_cancel₀ (letter_ne_zero ko.pos.ne' ha)]
  have out : a + star a = 0 := by
    rw [star_add, star_one, star_mul', star_natCast] at eq
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr qp.ne_zero : (q : ℂ) ≠ 0)
    linear_combination eq - (q : ℂ) ^ 2 * unit
  have opposite := eq_neg_of_add_eq_zero_left out
  have e : a ^ k = 1 := ha
  have t := e
  rw [opposite, ko.neg_pow, ← star_pow, t, star_one] at e
  norm_num at e

theorem adjusted_power (s : Adjusted A X) (gone : (X.map (· ^ q)).sum = 0) :
    let U := rowSum (fun i => A i ^ q)
    U * star U = 1 := by
  dsimp only
  rw [← row_power]
  rcases s with ⟨_, rfl⟩ | ⟨_, e⟩
  · rw [Assembly.completed, Multiset.map_cons, Multiset.sum_cons, one_pow] at gone
    rw [eq_neg_of_add_eq_zero_right gone]
    simp
  rw [e, Multiset.map_add, Multiset.sum_add, gone]
  simp

variable [Group G]

theorem no_long_single (ko : Odd k) (low : 5 ≤ k.minFac) (pair : (A, B) ∈ legendrePairs k G)
    (split : ∀ t : G, t ≠ 1 → Cycles k (rowBag (correctedList A B t)))
    (s : Single k q A) (n : q + 1 = Fintype.card G) (other : Adjusted B X)
    (gone : (X.map (· ^ q)).sum = 0) : False := by
  obtain ⟨a, ha, adj⟩ := s.form
  have eq := (adj.plus (by rwa [card_cycleBag])).2
  have e := forced_energy ko.pos pair split s.prime
    ⟨a ^ q, .inl (by rw [eq, powerCount_add, powerCount_cycle s.prime]; omega)⟩
    (by have := Nat.mul_le_mul_right (2 * q + 2 - Fintype.card G) low; omega)
    (fun Y cy h => no_short_cycles cy (by omega) (by omega))
  have b := adjusted_power other gone
  dsimp only at e b
  rw [b, ← row_power, eq, Multiset.map_add, Multiset.sum_add, collapse s.prime,
    Multiset.map_singleton, Multiset.sum_singleton, one_pow, ← n, Nat.add_sub_cancel] at e
  exact forbidden ko s.prime (letter_pow ha) e

end ConductorDescent.Interval.Small
