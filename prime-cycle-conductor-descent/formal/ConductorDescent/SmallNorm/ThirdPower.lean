module

public import ConductorDescent.SmallNorm.LagProduct
public import ConductorDescent.SmallNorm.PowerMultiplicity
public import ConductorDescent.Applications.LengthCycles
import ConductorDescent.Interval.PowerImages

/-!
# Projecting triangles and pentagons onto three labels

A power prime to three that maps the alphabet into the fifteenth
roots keeps the three vertices of each triangle distinct. Taking
fifth powers preserves this property and collapses each pentagon.
The original product controls the number of pentagons contracted
to the identity.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary ConductorDescent.Interval

universe u

variable {k n : ℕ} {a z : ℂ} {X : Multiset ℂ}

/-- A power that lands in the fifteenth roots while keeping the triangles. -/
structure ThirdPower (k n : ℕ) : Prop where
  pos : 0 < k
  lands : k ∣ n * 15
  cop : Nat.Coprime 3 n

theorem ThirdPower.identity : ThirdPower 15 1 := ⟨by decide, by decide, by decide⟩

theorem ThirdPower.third (h : ThirdPower k n) (ha : a ∈ roots k) :
    (a ^ (n * 5)) ^ 3 = 1 := by
  rw [← pow_mul, mul_assoc]
  exact letter_of_dvd h.lands ha

theorem ThirdPower.triangle (h : ThirdPower k n) (ha : a ∈ roots k) (hz : z ^ 3 = 1) :
    powerCount (n * 5) z (cycleBag 3 a) = 1 := by
  rw [count_coprime h.pos ha (by decide) (h.cop.mul_right (by decide)), hz,
    h.third ha, ite_eq_left rfl]

theorem ThirdPower.counts (h : ThirdPower k n)
    (split : LengthCycles k (fun q => q = 3 ∨ q = 5) X) :
    ∃ t p e : ℕ, X.card = 3 * t + 5 * p ∧ powerCount (n * 5) 1 X = t + 5 * e ∧
      e ≤ p ∧ (e = p → X.prod ^ (n * 5) = 1) ∧
      (e + 1 = p → X.prod ^ (n * 5) ≠ 1) := by
  induction split with
  | nil => exact ⟨0, 0, 0, by simp [powerCount]⟩
  | @cons q a qp _ ha alt Y _ ih =>
    obtain ⟨t, p, e, mass, score, low, unit, miss⟩ := ih
    rw [Multiset.card_add, card_cycleBag, powerCount_add, Multiset.prod_add,
      mul_pow, mass, score]
    rcases alt with rfl | rfl
    · rw [h.triangle ha (one_pow _), odd_cycle_product (by decide), ← pow_mul,
        mul_comm 3 (n * 5), pow_mul a (n * 5) 3, h.third ha, one_mul]
      exact ⟨t + 1, p, e, by omega, by omega, low, unit, miss⟩
    rw [count_full qp (dvd_mul_left 5 n), odd_cycle_product (by decide), ← pow_mul,
      mul_comm 5 (n * 5), pow_mul a (n * 5) 5]
    by_cases base : a ^ (n * 5) = 1
    · rw [ite_eq_left base, base, one_pow, one_mul]
      exact ⟨t, p + 1, e + 1, by omega, by omega, by omega, fun _ => unit (by omega),
        fun _ => miss (by omega)⟩
    rw [ite_eq_right base]
    refine ⟨t, p + 1, e, by omega, by omega, by omega, by omega, fun same => ?_⟩
    rw [unit (by omega), mul_one]
    exact fun high => base (coprime_roots (by decide : Nat.Coprime 5 3) high (h.third ha))

theorem restrict_three_five (split : Cycles k X)
    (only : ∀ q : ℕ, q.Prime → q ∣ k → q = 3 ∨ q = 5) :
    LengthCycles k (fun q => q = 3 ∨ q = 5) X := by
  induction split with
  | nil => exact .nil
  | cons q a qp qd ha _ ih => exact .cons q a qp qd ha (only q qp qd) ih

end ConductorDescent.SmallNorm
