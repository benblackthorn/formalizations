module

import Mathlib.Algebra.BigOperators.Field
public import Cyc22IntegralDial

/-! Coefficient of a product, reindexed by the actual moment degree k=r+i. -/

public section

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
namespace IntegralJet

open Polynomial

variable {U : Keys}

/-- Contribution of one normalized moment to a coefficient at a given level. -/
@[expose] noncomputable def term (u : IntegralDual U) (a : Weights)
    (z : F) (j r k : ℕ) : F :=
  dial a (k + 10 - j) r * (moment u r k / (u.D : F)) / (k.factorial : F) * z ^ k

private theorem trim (u : IntegralDual U) (a : Weights) (z : F) (j : ℕ)
    {r : ℕ} (hr : r < U.card) :
    (∑ k ∈ (Finset.range 11).filter (fun k => r ≤ k ∧ k ≤ r + j), term u a z j r k) =
      ∑ k ∈ Finset.range 11, term u a z j r k := by
  refine Finset.sum_subset (Finset.filter_subset _ _) ?_
  intro k hk hbad
  have h : ¬ (r ≤ k ∧ k ≤ r + j) := fun e => hbad (Finset.mem_filter.mpr ⟨hk, e⟩)
  by_cases hkr : k < r
  · rw [term, moment_low u hr (lt_trans hkr hr), ite_eq_right (ne_of_gt hkr),
      zero_div, mul_zero, zero_div, zero_mul]
  · rw [term, dial, ite_eq_right (by omega : ¬ k + 10 - j ≤ r + 10),
      zero_mul, zero_div, zero_mul]

private theorem one_entry (u : IntegralDual U) (a : Weights) (z : F)
    {r j i k : ℕ} (hr : r < U.card) (hj : r + j < 11) (he : i + k = j) :
    (normalRow u r z).coeff i * (a r).coeff k = term u a z j r (r + i) := by
  rw [row_jet u hr z i (by omega), term, dial,
    ite_eq_left (by omega : r + i + 10 - j ≤ r + 10),
    show r + 10 - (r + i + 10 - j) = k by omega]
  simp only [div_eq_mul_inv]
  ring

theorem split_entry (u : IntegralDual U) (a : Weights) (z : F)
    {r j : ℕ} (hr : r < U.card) (hj : r + j < 11) :
    (normalRow u r z * a r).coeff j = ∑ k ∈ Finset.range 11, term u a z j r k := by
  rw [coeff_mul, ← trim u a z j hr]
  refine Finset.sum_bij (fun p _ => r + p.1) ?_ ?_ ?_ ?_
  · intro p hp
    have he : p.1 + p.2 = j := Finset.mem_antidiagonal.mp hp
    rw [Finset.mem_filter, Finset.mem_range]
    omega
  · intro p hp t ht e
    have ep : p.1 + p.2 = j := Finset.mem_antidiagonal.mp hp
    have et : t.1 + t.2 = j := Finset.mem_antidiagonal.mp ht
    apply Prod.ext <;> omega
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    refine ⟨(k - r, j - (k - r)), Finset.mem_antidiagonal.mpr ?_, ?_⟩
    · change k - r + (j - (k - r)) = j
      omega
    · change r + (k - r) = k
      omega
  · intro p hp
    exact one_entry u a z hr hj (Finset.mem_antidiagonal.mp hp)

theorem bundle_coeff (u : IntegralDual U) (a : Weights) (z : F) {j : ℕ}
    (h : U.card + j ≤ 11) :
    (bundle u a z).coeff j = ∑ k ∈ Finset.range 11, pick u a j k * z ^ k := by
  rw [bundle, sum_coeff]
  simp only [pick, power, Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun r hr => ?_)
  exact split_entry u a z (Finset.mem_range.mp hr)
    (by have := Finset.mem_range.mp hr; omega)

end IntegralJet
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
