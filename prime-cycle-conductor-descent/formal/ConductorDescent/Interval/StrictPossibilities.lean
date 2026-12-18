module

public import ConductorDescent.Interval.StrictCapacity

/-!
# Unequal odd rows

Only two unequal pairs of lengths survive the crossing test
alone. They need a separate comparison with the companion row.
-/

public section

namespace ConductorDescent.Interval.Strict

universe u v

open Boundary Finset Time
open scoped Classical

variable {k q r : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}

theorem primes (qp : q.Prime) (lo : 7 ≤ q) (hi : q ≤ 26) :
    q = 7 ∨ q = 11 ∨ q = 13 ∨ q = 17 ∨ q = 19 ∨ q = 23 := by
  have check : ∀ p : Fin 27, 7 ≤ p.val → p.val.Prime →
      p.val = 7 ∨ p.val = 11 ∨ p.val = 13 ∨ p.val = 17 ∨ p.val = 19 ∨ p.val = 23 := by
    decide
  exact check ⟨q, by omega⟩ lo qp

theorem Double.options (h : Double k q r A) (ko : Odd k) (least : 7 = k.minFac)
    (hi : Fintype.card G ≤ 25) (pair : (A, B) ∈ legendrePairs k G) :
    q = r ∨ (q = 11 ∧ r = 13) ∨ (q = 7 ∧ r = 17 ∧ Fintype.card G = 25) := by
  have := h.total
  have := (h.lower least)
  have := h.sorted
  have := primes h.left (h.lower least) (by omega)
  have := primes h.right (by omega) (by omega)
  by_cases diff : q = r
  · exact .inl diff
  by_cases large : 17 ≤ r ∧ 2 * (Fintype.card G + 1) < 35 + r
  · have left : q = 7 := by omega
    have cap := h.large ko least hi pair large.1 diff large.2
    rw [left] at cap
    omega
  by_cases small : q = 7 ∧ r ≤ 13
  · have top : Fintype.card G ≤ 21 := by omega
    obtain ⟨c, positive⟩ := h.capacity ko least (by omega) pair diff
      (c := 4) (fun _ _ _ pack size => (six ko least pack (by omega) size).2.1 top (by omega))
    rw [small.1] at c positive
    omega
  omega

theorem Double.below (h : Double k q r A) (ko : Odd k) (least : 7 = k.minFac)
    (hi : Fintype.card G ≤ 25) (pair : (A, B) ∈ legendrePairs k G)
    (low : 23 ≤ Fintype.card G) :
    Cover 143 2 1 (rowBag A) ∨ (q = 7 ∧ r = 17 ∧ Fintype.card G = 25) := by
  rcases h.options ko least hi pair with same | ⟨rfl, rfl⟩ | long
  · have := h.total
    have := primes h.left (h.lower least) (by omega)
    have split : (q = 11 ∧ r = 11) ∨ (q = 13 ∧ r = 13) := by omega
    rcases split with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact .inl (h.cover (by decide) (by decide))
  · exact .inl (h.cover (by decide) (by decide))
  exact .inr long

end ConductorDescent.Interval.Strict
