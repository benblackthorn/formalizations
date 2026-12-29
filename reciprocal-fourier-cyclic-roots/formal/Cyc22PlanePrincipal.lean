module

public import Cyc22PlaneQuintic
import Mathlib.Algebra.Polynomial.Degree.Domain

/-! A low-degree square correction forces the signed fifth-power partition. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

open Polynomial

theorem forced_fifth {p b : Polynomial F} {h : F}
    (hp : p.coeff 5 ≠ 0) (hb : b.natDegree ≤ 2)
    (e : (p - principal p h) * (p + principal p h) =
      b * b - C (p.coeff 5 * p.coeff 5)) : p = principal p h := by
  have high : 5 ≤ (p + principal p h).natDegree := by
    apply le_natDegree_of_ne_zero
    rw [coeff_add, fifth_principal, ← two_mul]
    exact mul_ne_zero (by decide) hp
  have hz : p + principal p h ≠ 0 := by
    intro q
    rw [q, natDegree_zero] at high
    omega
  by_contra hn
  have low := correction_degree p b hb
  rw [← e, natDegree_mul (sub_ne_zero.mpr hn) hz] at low
  omega

theorem forced_constant {p b : Polynomial F} {h : F}
    (ht : p = principal p h)
    (e : (p - principal p h) * (p + principal p h) =
      b * b - C (p.coeff 5 * p.coeff 5)) :
    ∃ s : F, (s = 1 ∨ s = -1) ∧ b = C (p.coeff 5 * s) := by
  have hz : (b - C (p.coeff 5)) * (b + C (p.coeff 5)) = 0 := by
    calc
      _ = b * b - C (p.coeff 5 * p.coeff 5) := by rw [map_mul]; ring
      _ = 0 := by rw [← e, ← ht, sub_self, zero_mul]
  rcases mul_eq_zero.mp hz with d | d
  · refine ⟨1, Or.inl rfl, ?_⟩
    rw [mul_one, sub_eq_zero.mp d]
  · refine ⟨-1, Or.inr rfl, ?_⟩
    rw [mul_neg_one, map_neg]
    exact eq_neg_of_add_eq_zero_left d

theorem degree_cap {n : ℕ} {p : Polynomial F}
    (h : p = 0 ∨ p.natDegree < n + 1) :
    p.natDegree ≤ n := by
  rcases h with e | e
  · rw [e, natDegree_zero]
    exact Nat.zero_le _
  · omega

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane
