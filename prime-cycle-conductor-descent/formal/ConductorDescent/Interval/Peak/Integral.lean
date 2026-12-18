module

public import ConductorDescent.Interval.Peak.ExitBound
import Mathlib.Tactic.Linarith

/-!
# The integer rounding at the first admissible prime
-/

public section

namespace ConductorDescent.Interval.Peak

open Finset
open scoped Classical

universe u

variable {G : Type u} [Group G] [Fintype G] {p : ℕ}

namespace Exit

private theorem point (z k : ℕ) : (2*k+1)*z ≤ z^2 + k*(k+1) := by
  rcases le_or_gt z k with h|h
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    nlinarith
  obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le (show k+1 ≤ z from h)
  rw [e]
  nlinarith

theorem lower (S H B : Finset G) (zero : ∀ x ∈ B, visits S H x = 0) (k : ℕ) :
    (2*k+1)*(H.card*S.card) ≤ (∑ x, visits S H x ^ 2) + Bᶜ.card*(k*(k+1)) := by
  have h := sum_le_sum (s := Bᶜ) (fun z _ => point (visits S H z) k)
  have restore (i : ℕ) (pos : i ≠ 0) :
      (∑ x ∈ Bᶜ, visits S H x ^ i) = ∑ x, visits S H x ^ i := by
    apply sum_subset (subset_univ _)
    intro x _ hx
    rw [zero x (by simpa using hx),zero_pow pos]
  have one := restore 1 (by decide)
  simp only [pow_one] at one
  rw [← mul_sum,one,first,sum_add_distrib,restore 2 (by decide),sum_const,smul_eq_mul] at h
  exact h

variable {S T B H : Finset G}

theorem Census.necessary (c : Census p S T) {k : ℕ} (h : H.card = 2*k)
    (zero : ∀ x ∈ B, visits S H x = 0) :
    8*k*p ≤ (k+2)*Bᶜ.card + k*Fintype.card G := by
  have l := lower S H B zero (k+1)
  have r := lower T H ∅ (by simp) k
  rw [c.a,h] at l
  rw [c.b,h,compl_empty,card_univ] at r
  have upper := c.upper H
  rw [h] at upper
  apply Nat.le_of_mul_le_mul_left _ (show 0 < k+1 by omega)
  nlinarith only [l,r,upper]

private theorem bound {b m k n : ℕ} (lo : 11 ≤ p) (ord : n+1 = 4*p)
    (size : b = p ∨ b+1 = p) (comp : m + b = n) (eq : 2*k + (2*b+p) = n)
    (le : 8*k*p ≤ (k+2)*m + k*n) : False := by
  have cp : k*n + k = k*(4*p) := by rw [← ord,mul_add,mul_one]
  have cm : k*m + k*b = k*n := by rw [← mul_add,comp]
  have h : k*(b+2) ≤ 2*m := by nlinarith only [cp,cm,le]
  have e := congrArg (fun i => i*(b+2)) eq
  have f := congrArg (fun i => i*(b+2)) ord
  rcases size with e'|e'
  · subst b
    nlinarith
  subst p
  nlinarith

theorem Census.contradiction (c : Census p S T) (odd : Odd p)
    (b : B.card = p ∨ B.card+1 = p) (eq : H.card + (2*B.card+p) = Fintype.card G)
    (zero : ∀ x ∈ B, visits S H x = 0) : False := by
  have ord := c.n
  have lo := c.lo
  have e : Even H.card := by
    obtain ⟨i,hi⟩ := odd
    exact ⟨H.card/2,by omega⟩
  obtain ⟨k,h⟩ := e
  rw [← two_mul] at h
  rw [h] at eq
  have comp : Bᶜ.card + B.card = Fintype.card G := by rw [card_compl_add_card]
  exact bound lo (by omega) b comp eq (c.necessary h zero)

end Exit

end ConductorDescent.Interval.Peak
