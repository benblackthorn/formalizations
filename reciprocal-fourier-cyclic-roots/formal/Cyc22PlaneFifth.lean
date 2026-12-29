module

public import Cyc22PlaneBalanced
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic

/-! The missing-key quintic and the first nonzero coefficient of the signed fault. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

open Polynomial

/-- Fifth power at the actual missing key, with the original leading coefficient. -/
@[expose] noncomputable def principal (p : Polynomial F) (h : F) : Polynomial F :=
  C (p.coeff 5) * (X - C h) ^ 5

theorem square_fifth {x h : F} (hx : x ≠ h) : ((x - h) ^ 5) ^ 2 = 1 := by
  rw [← pow_mul]
  simpa only [ZMod.card] using
    FiniteField.pow_card_sub_one_eq_one (x - h) (sub_ne_zero.mpr hx)

theorem bound_principal (p : Polynomial F) (h : F) :
    (principal p h).natDegree ≤ 5 := by
  apply (natDegree_C_mul_le (p.coeff 5) ((X - C h) ^ 5)).trans
  exact le_of_eq (by rw [natDegree_pow, natDegree_X_sub_C, mul_one])

theorem fifth_principal (p : Polynomial F) (h : F) :
    (principal p h).coeff 5 = p.coeff 5 := by
  have e := ((monic_X_sub_C h).pow 5).coeff_natDegree
  rw [natDegree_pow, natDegree_X_sub_C, mul_one] at e
  rw [principal, coeff_C_mul, e, mul_one]

theorem cut_fifth {p : Polynomial F} (hp : p.natDegree ≤ 5) (hc : p.coeff 5 = 0) :
    p.natDegree ≤ 4 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_cases h : n = 5
  · rw [h, hc]
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem lower_degree {p : Polynomial F} (hp : p.natDegree ≤ 5) (h : F) :
    (p - principal p h).natDegree ≤ 4 := by
  apply cut_fifth ((natDegree_sub_le _ _).trans (max_le hp (bound_principal p h)))
  rw [coeff_sub, fifth_principal, sub_self]

theorem fifth_ne {P N : Keys} {p b : Polynomial F}
    (cp : P.card = 5) (cn : N.card = 5) (hp : p.natDegree ≤ 5)
    (hb : b.natDegree ≤ 2) (nz : b ≠ 0)
    (pos : ∀ x ∈ P, p.eval x + b.eval x = 0)
    (neg : ∀ x ∈ N, p.eval x - b.eval x = 0) : p.coeff 5 ≠ 0 := by
  intro h
  have low := cut_fifth hp h
  have e : p + b = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ P
    · intro x hx
      rw [eval_add, pos x hx]
    · have hsum := natDegree_add_le p b
      omega
  apply nz
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ N
  · intro x hx
    have z : p.eval x + b.eval x = 0 := by rw [← eval_add, e, eval_zero]
    have t : (2 : F) * b.eval x = 0 := by
      calc
        _ = p.eval x + b.eval x - (p.eval x - b.eval x) := by ring
        _ = 0 := by rw [z, neg x hx, sub_zero]
    exact (mul_eq_zero.mp t).resolve_left (by decide)
  · omega

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane
