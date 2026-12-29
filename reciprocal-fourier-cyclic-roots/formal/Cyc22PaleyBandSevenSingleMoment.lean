module

public import Cyc22PaleyBandSevenSingleDichotomy
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace Single

open SevenField

namespace Factor

/-- Four admissible triples of quartic coefficients. -/
abbrev Signature (A B C : F) : Prop :=
  (A = 3 ∧ B = 0 ∧ C = 4) ∨ (A = 6 ∧ B = 0 ∧ C = 4) ∨
  (A = 4 ∧ B = 5 ∧ C = 0) ∨ (A = 2 ∧ B = 2 ∧ C = 6)

/-- Monic quartic weight without a cubic term. -/
@[expose] def weight (A B C x : F) : F := x^4+A*x^2+B*x+C

/-- Power moment over the chosen keys with the monic quartic weight. -/
@[expose] def mu (A B C : F) (N : Keys) (j : ℕ) : F :=
  ∑ x ∈ N, x^j * weight A B C x

variable {A B C : F} {N : Keys}

theorem pair_mu {x y : F} (h : x ≠ y) (j : ℕ) :
    mu A B C {x,y} j = x^j*weight A B C x + y^j*weight A B C y := by
  simp [mu,h]

theorem triple_mu {x y z : F} (h : x ≠ y) (i : x ≠ z) (k : y ≠ z) (j : ℕ) :
    mu A B C {x,y,z} j =
      x^j*weight A B C x + (y^j*weight A B C y + z^j*weight A B C z) := by
  simp [mu,h,i,k]

theorem first_pair {x y : F} (h : x ≠ y) (h₀ : mu A B C {x,y} 0 = 0)
    (hn : weight A B C x ≠ 0) : mu A B C {x,y} 1 ≠ 0 := by
  intro h₁
  rw [pair_mu h] at h₀ h₁
  apply mul_ne_zero (sub_ne_zero.mpr h) hn
  linear_combination h₁ - y*h₀

/-- At two or three nonzero-weight sites the first three moments
cannot all vanish. No division by a possibly zero first moment. -/
theorem live (m : N.card = 2 ∨ N.card = 3)
    (hn : ∀ x ∈ N, weight A B C x ≠ 0) (h₀ : mu A B C N 0 = 0)
    (h₁ : mu A B C N 1 = 0) : mu A B C N 2 ≠ 0 := by
  rcases m with h|h
  · obtain ⟨x,y,hxy,rfl⟩ := Finset.card_eq_two.mp h
    exact (first_pair hxy h₀ (hn x (Finset.mem_insert_self _ _)) h₁).elim
  · obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := Finset.card_eq_three.mp h
    intro h₂
    rw [triple_mu hxy hxz hyz] at h₀ h₁ h₂
    apply mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hxy) (sub_ne_zero.mpr hxz))
      (hn x (Finset.mem_insert_self _ _))
    linear_combination h₂ - (y+z)*h₁ + y*z*h₀

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
