module

public import ConductorDescent.Applications.BandDual
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# A root off the unitary subgroup

If every root obeyed x σ(x) = 1, reversing and applying σ
would preserve each linear factor, including multiplicities.
This gives a root obstruction over any algebraically closed field.
-/

public section

namespace ConductorDescent.HeightFactors

open Motion Crossings

open Polynomial

variable {K : Type*} [Field K] {P Q R S : K[X]} {w : ℕ}

private theorem linear_factor (σ : K →+* K) {x : K} (hx : x * σ x = 1) :
    X - C x ∣ reciprocal σ (X - C x) := by
  apply dvd_iff_isRoot.mpr
  rw [IsRoot.def, reciprocal, Polynomial.reverse, natDegree_X_sub_C,
    reflect_sub, reflect_one_X, reflect_C, Polynomial.map_sub,
    Polynomial.map_mul, map_C, Polynomial.map_one, pow_one, map_X, eval_sub,
    eval_one, eval_mul, eval_C, eval_X, mul_comm, hx, sub_self]

theorem preserved [IsAlgClosed K] (σ : K →+* K) (P : K[X])
    (h : ∀ x, P.IsRoot x → x * σ x = 1) : P ∣ reciprocal σ P := by
  by_cases hz : P = 0
  · rw [hz, reciprocal, reverse_zero, Polynomial.map_zero]
  by_cases hd : P.natDegree = 0
  · have hc := eq_C_of_natDegree_eq_zero hd
    have hn : P.coeff 0 ≠ 0 := by
      intro he
      exact hz (hc.trans (by rw [he, map_zero]))
    have hu : IsUnit P := hc.symm ▸ (isUnit_iff_ne_zero.mpr hn).map C
    exact hu.dvd
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root P
    (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hd)).ne'
  obtain ⟨Q, hp⟩ := dvd_iff_isRoot.mpr hx
  have ht : Q ≠ 0 := by
    intro he
    exact hz (hp.trans (by rw [he, mul_zero]))
  have hn : Q.natDegree < P.natDegree := by
    rw [hp, natDegree_mul (X_sub_C_ne_zero x) ht, natDegree_X_sub_C]
    omega
  have he (y : K) (hy : Q.IsRoot y) : y * σ y = 1 := by
    apply h
    rw [hp, IsRoot.def, eval_mul, IsRoot.def.mp hy, mul_zero]
  have hr := preserved σ Q he
  rw [hp, reciprocal, reverse_mul_of_domain, Polynomial.map_mul]
  exact mul_dvd_mul (linear_factor σ (h x hx)) hr
termination_by P.natDegree

end ConductorDescent.HeightFactors
