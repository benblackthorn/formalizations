module

import Mathlib.Algebra.BigOperators.Field
public import Cyc22IntegralBundles

/-! The diagonal weight h=n+10−j retains the sign of n−j without integer truncation. -/

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming factorial_unit → factorial_live

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
namespace IntegralJet

open Polynomial

/-- Factorially scaled coefficient selected from the polynomial row weights. -/
@[expose] noncomputable def dial (a : Weights) (h r : ℕ) : F :=
  if h ≤ r + 10 then (r.factorial : F) * (a r).coeff (r + 10 - h) else 0

variable {U : Keys}

/-- Weighted sum of the normalized dual coefficients at a residue. -/
@[expose] noncomputable def massRow (u : IntegralDual U) (a : Weights) (h : ℕ) (x : F) : F :=
  ∑ r ∈ Finset.range U.card, dial a h r * ((u.mu r x : F) / (u.D : F))

/-- Combination of normalized dual moments with the selected factorial weights. -/
@[expose] noncomputable def power (u : IntegralDual U) (a : Weights) (h n : ℕ) : F :=
  ∑ r ∈ Finset.range U.card, dial a h r * (moment u r n / (u.D : F))

theorem power_sum (u : IntegralDual U) (a : Weights) (h n : ℕ) :
    power u a h n = ∑ x ∈ U, massRow u a h x * x ^ n := by
  simp only [power, moment, massRow, Finset.sum_mul, Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => ?_))
  ring

theorem power_low (u : IntegralDual U) (a : Weights) (h : ℕ)
    {n : ℕ} (hn : n < U.card) : power u a h n = dial a h n := by
  rw [power, Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr hn)]
  · rw [moment_low u hn hn, ite_eq_left rfl, div_self u.unit, mul_one]
  · intro r hr he
    rw [moment_low u (Finset.mem_range.mp hr) hn, ite_eq_right he, zero_div, mul_zero]

/-- Selected power at a shifted degree divided by the factorial. -/
@[expose] noncomputable def pick (u : IntegralDual U) (a : Weights) (j n : ℕ) : F :=
  power u a (n + 10 - j) n / (n.factorial : F)

theorem pick_low (u : IntegralDual U) (a : Weights) {j n : ℕ}
    (hj : j < 11) (hn : n < U.card) : pick u a j n = (a n).coeff j := by
  have hu := Finset.card_le_univ U
  rw [ZMod.card] at hu
  rw [pick, power_low u a _ hn, dial, ite_eq_left (by omega : n + 10 - j ≤ n + 10),
    show n + 10 - (n + 10 - j) = j by omega]
  apply (div_eq_iff (factorial_live (by omega : n < 11))).mpr
  exact mul_comm _ _

theorem pick_far (u : IntegralDual U) (a : Weights) {j n : ℕ}
    (h : U.card + j ≤ n) : pick u a j n = 0 := by
  have e : power u a (n + 10 - j) n = 0 := by
    unfold power
    apply Finset.sum_eq_zero
    intro r hr
    have hm := Finset.mem_range.mp hr
    rw [dial, ite_eq_right (by omega : ¬ n + 10 - j ≤ r + 10), zero_mul]
  rw [pick, e, zero_div]

end IntegralJet
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
