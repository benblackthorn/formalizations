module

public import Cyc22TwelveSingleSevenLimit
public import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.ZMod.Basic

/-! A signed evaluation law is a literal divisibility statement on the ten nonzero keys. -/

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
namespace SingleSeven

open Legendre.Kary.Signed.Laurent.FourierNewton

open Legendre.Kary.Signed.C22PrimeNewton (primeFact)
attribute [local instance] primeFact
open Polynomial

/-- Polynomial cutting out the nonzero elements modulo eleven. -/
@[expose] noncomputable def shell : Polynomial K := X^10 - 1

theorem shell_monic : shell.Monic :=
  monic_X_pow_sub_one (R := K) (n := 10) (by decide)

theorem shell_degree : shell.natDegree = 10 := by
  have h : (1 : Polynomial K).natDegree < (X^10 : Polynomial K).natDegree := by
    rw [natDegree_one, natDegree_X_pow]
    decide
  rw [shell, natDegree_sub_eq_left_of_natDegree_lt h, natDegree_X_pow]

theorem on_puncture (P : Polynomial K)
    (h : ∀ x : K, x ≠ 0 → P.eval x = 0) : shell ∣ P := by
  have hn : shell ≠ 1 := by
    intro he
    have hh := shell_degree
    rw [he, natDegree_one] at hh
    omega
  apply (modByMonic_eq_zero_iff_dvd shell_monic).mp
  refine (P %ₘ shell).eq_zero_of_natDegree_lt_card_of_eval_eq_zero'
    (Finset.univ.erase (0 : K)) ?_ ?_
  · intro x hx
    have hx' := (Finset.mem_erase.mp hx).1
    have h10 : x^10 = 1 := ZMod.pow_card_sub_one_eq_one hx'
    have hz : shell.eval x = 0 := by
      rw [shell, eval_sub, eval_pow, eval_X, eval_one, h10, sub_self]
    rw [modByMonic_eq_sub_mul_div, eval_sub, eval_mul, hz, zero_mul, sub_zero]
    exact h x hx'
  · have hd := natDegree_modByMonic_lt P shell_monic hn
    rw [shell_degree] at hd
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      show Fintype.card K = 11 from ZMod.card 11]
    exact hd

end SingleSeven
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
end
