module

public import BHP3ListedRoute
import BHP3GaussProviderR2
import BHP3SpectralPhi
public import Mathlib.Data.Fintype.Sum

import Mathlib.Algebra.BigOperators.Fin

public section

namespace BHP3Rect.Spectrum.Listed
open Polynomial BHP3CRT.Cubic

/-- Labels for the two signs and four nontrivial fifth roots. -/
abbrev Static := Bool ⊕ Fin 4

/-- Static eigenvalue associated with a sign or a positive power of the fifth root. -/
@[expose] noncomputable def stable (z : ℂ) : Static → ℂ
  | .inl false => 1
  | .inl true => -1
  | .inr i => z^(i.val+1)

/-- Multiplicities of one, minus one and the four nontrivial fifth roots. -/
@[expose] def stableMult : Static → ℕ
  | .inl false => 19
  | .inl true => 1
  | .inr _ => 2

variable {z : ℂ}

theorem stable_ten (hz : z^5 = 1) (i : Static) : (stable z i)^10 = 1 := by
  rcases i with (b | i)
  · cases b <;> simp only [stable] <;> ring1
  · change (z^(i.val+1))^10 = 1
    rw [show (10 : ℕ) = 5*2 by decide, pow_mul, fifth_power hz, one_pow]

private theorem minus_ne : (-1 : ℂ) ≠ 1 := by
  intro he
  apply two_ne
  linear_combination -he

private theorem nd (hz : IsPrimitiveRoot z 5) (b : Bool) (i : Fin 4) :
    stable z (.inl b) ≠ stable z (.inr i) := by
  cases b
  · intro he
    have h : z^(i.val+1) = z^0 := he.symm.trans (pow_zero _).symm
    exact Nat.succ_ne_zero i.val (hz.pow_inj (Nat.succ_lt_succ i.isLt) (by decide) h)
  · intro he
    have h := fifth_power hz.pow_eq_one (i.val+1)
    change (-1 : ℂ) = z^(i.val+1) at he
    rw [← he] at h
    exact minus_ne ((show (-1 : ℂ) = (-1)^5 by ring1).trans h)

theorem stable_inj (hz : IsPrimitiveRoot z 5) : Function.Injective (stable z) := by
  rintro (b|i) (c|j) h
  · cases b <;> cases c
    · rfl
    · exact (minus_ne h.symm).elim
    · exact (minus_ne h).elim
    · rfl
  · exact (nd hz b j h).elim
  · exact (nd hz c i h.symm).elim
  · have he : i.val+1 = j.val+1 :=
      hz.pow_inj (Nat.succ_lt_succ i.isLt) (Nat.succ_lt_succ j.isLt) h
    exact congrArg Sum.inr (Fin.ext (Nat.succ.inj he))

private theorem four_lines (hz : IsPrimitiveRoot z 5) :
    (∏ i : Fin 4, ((X : ℂ[X]) - C (z^(i.val+1)))) = phi (X : ℂ[X]) := by
  have hn : (Integral.powers z hz.pow_eq_one).val 1 ≠ 1 := by
    rw [Integral.powers_one]
    intro he
    exact (by decide : ¬ ((5 : ℕ) ∣ 1)) (hz.dvd_of_pow_eq_one 1 ((pow_one z).trans he))
  have hp := phase_eq hn
  rw [Integral.powers_one] at hp
  have k := hz.pow_eq_one
  have h₂ : (z^2)^3 = z := by linear_combination z * k
  have h₃ : (z^3)^3 = z^4 := by linear_combination z^4 * k
  have h₄ : (z^4)^3 = z^2 := by linear_combination (z^2*(z^5+1)) * k
  rw [← linear_orbit hp, Fin.prod_univ_four]
  unfold orbit linearFactor
  rw [h₂, h₃, h₄]
  change (X-C (z^1))*(X-C (z^2))*(X-C (z^3))*(X-C (z^4)) = _
  rw [pow_one]
  ring1

theorem stable_weighted (hz : IsPrimitiveRoot z 5) :
    (∏ i : Static, ((X : ℂ[X]) - C (stable z i))^stableMult i) =
      (X-1)^19 * (X+1) * (phi (X : ℂ[X]))^2 := by
  rw [Fintype.prod_sum_type, bool_prod]
  change ((X-C (1 : ℂ))^19 * (X-C (-1 : ℂ))^1) *
    (∏ i : Fin 4, ((X : ℂ[X])-C (z^(i.val+1)))^2) = _
  rw [pow_one, map_neg, map_one, sub_neg_eq_add, ← four_lines hz]
  simp only [pow_two, Finset.prod_mul_distrib]

end BHP3Rect.Spectrum.Listed
