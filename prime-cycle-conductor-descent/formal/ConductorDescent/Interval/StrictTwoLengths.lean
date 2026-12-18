module

public import ConductorDescent.Interval.StrictLag

/-!
# Two possible lengths in a lag partition

Count the base terms separately and sharpen the length
bound when two different primes are required.
-/

public section

namespace ConductorDescent.Interval.Strict

universe u v

open Boundary Finset Time
open scoped Classical

variable {k q r : ℕ} {X : Multiset ℂ} {L : List ℕ}

theorem two_lengths (pack : Packing k X L) (hk : k ≠ 0) (qp : q.Prime) (rp : r.Prime)
    (only : ∀ x ∈ L, x = q ∨ x = r) :
    ∃ i j : ℕ, L.sum = q * i + r * j ∧ powerCount r 1 X ≤ i + r * j := by
  induction pack with
  | nil => exact ⟨0, 0, by simp, by simp [powerCount]⟩
  | @cons s a _ _ sp _ ha _ ih =>
    obtain ⟨i, j, len, bound⟩ := ih (fun x hx => only x (List.mem_cons_of_mem _ hx))
    rw [List.sum_cons, powerCount_add]
    by_cases e : s = r
    · subst s
      have := powerCount_le r 1 (cycleBag r a)
      rw [card_cycleBag] at this
      refine ⟨i, j + 1, ?_, ?_⟩ <;> rw [Nat.mul_succ] <;> omega
    obtain rfl := (only s (by simp)).resolve_right e
    have := powerCount_other hk rp qp e 1 ha
    exact ⟨i + 1, j, by rw [Nat.mul_succ]; omega, by omega⟩

theorem reserve_pair (pack : Packing k X L) (ko : Odd k) (least : 7 = k.minFac)
    (l : q ∈ L) (s : r ∈ L) (diff : q ≠ r) :
    q + r + 7 * L.length ≤ 14 + L.sum := by
  induction pack with
  | nil => simp at l
  | @cons u a _ _ up ud ha tail ih =>
    have := Nat.minFac_le_of_dvd up.two_le ud
    have bound := (tail.reserve ko least).2.2
    rw [List.sum_cons, List.length_cons]
    rcases List.mem_cons.mp l with rfl | lr
    · have := bound r ((List.mem_cons.mp s).resolve_left (Ne.symm diff))
      omega
    rcases List.mem_cons.mp s with rfl | sr
    · have := bound q lr
      omega
    have := ih lr sr
    omega

end ConductorDescent.Interval.Strict
