module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring

public section

namespace Legendre.Kary.Signed.C2pNewton

open scoped BigOperators

variable {R : Type*} [CommRing R]

/-- Column exponent v comes first, then the within-block row k.
No inverse or choice of denominator appears. -/
@[expose] def coeff (x : ℕ → R) : ℕ → ℕ → R
  | 0, k => if k = 0 then 1 else 0
  | v+1, k => (if k = 0 then 0 else coeff x v (k-1)) + x k * coeff x v k

/-- Newton basis polynomial as a product of differences from earlier nodes. -/
@[expose] def basis (x : ℕ → R) (z : R) (k : ℕ) : R :=
  ∏ h ∈ Finset.range k, (z - x h)

theorem basis_succ (x : ℕ → R) (z : R) (k : ℕ) :
    basis x z (k+1) = basis x z k * (z - x k) :=
  Finset.prod_range_succ _ k

theorem basis_zero_above (x : ℕ → R) (i k : ℕ) (h : i < k) :
    basis x (x i) k = 0 := by
  unfold basis
  exact Finset.prod_eq_zero (Finset.mem_range.mpr h) (sub_self _)

private theorem shift_at_node (x : ℕ → R) (i v : ℕ) :
    (∑ k ∈ Finset.range (i+1),
      basis x (x i) k * (if k = 0 then 0 else coeff x v (k-1))) =
    ∑ k ∈ Finset.range (i+1), basis x (x i) (k+1) * coeff x v k := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ _ i]
  simp [basis_zero_above x i (i+1) (Nat.lt_succ_self i)]

theorem expand_initial (x : ℕ → R) (i v : ℕ) :
    (∑ k ∈ Finset.range (i+1), basis x (x i) k * coeff x v k) = x i ^ v := by
  induction v with
  | zero =>
    simp [coeff, basis, mul_ite, Finset.sum_ite_eq', Finset.mem_range]
  | succ v ih =>
    simp only [coeff, mul_add, Finset.sum_add_distrib]
    rw [shift_at_node, ← Finset.sum_add_distrib, pow_succ, ← ih, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [basis_succ]
    ring

/-- Evaluate each monomial on the full block. No distinctness is needed
until comparing ranks, and no node can contribute past the current row. -/
theorem expand_block (x : ℕ → R) {n : ℕ} (i : Fin n) (v : ℕ) :
    (∑ k : Fin n, basis x (x i.val) k.val * coeff x v k.val) = x i.val ^ v := by
  rw [Fin.sum_univ_eq_sum_range (fun k => basis x (x i.val) k * coeff x v k) n]
  refine Eq.trans ?_ (expand_initial x i.val v)
  symm
  apply Finset.sum_subset (Finset.range_mono i.isLt)
  intro k _ hk
  have h : i.val < k := Nat.lt_of_not_ge (fun he => hk (Finset.mem_range_succ_iff.mpr he))
  rw [basis_zero_above x i.val k h, zero_mul]

end Legendre.Kary.Signed.C2pNewton
