module

public import ConductorDescent.SmallNorm.SparsePeriods
import ConductorDescent.Boundary.Splitting

/-!
# Weighted products over the base coset

The residue at each exponent is tested on the three families of
short cycles. Multiplicative averaging then removes these periods.
Longer periods cannot survive when fewer than eleven base cosets
meet the support.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary Finset

universe u

variable {G : Type u} [CommGroup G] {n k s p : ℕ} {ξ : ℂ} {w : ℕ → ℕ} {f : ℂ → G}

/-- A zero sum on each translated cycle in the base. -/
@[expose]
def CycleTest (n s p : ℕ) (w : ℕ → ℕ) : Prop :=
  ∀ i : Fin s, (∑ j : Fin p, w (i.val + s * j.val)) % n = 0

/-- Residues that annihilate all the short periods. -/
@[expose]
def BaseTest (n : ℕ) (w : ℕ → ℕ) : Prop :=
  CycleTest n 35 3 w ∧ CycleTest n 21 5 w ∧ CycleTest n 15 7 w

/-- Product of the translates with the prescribed exponents. -/
noncomputable def average (ξ : ℂ) (w : ℕ → ℕ) (f : ℂ → G) (z : ℂ) : G :=
  ∏ i : Fin 105, f (z * ξ ^ i.val) ^ w i.val

private theorem average_fixed (h : IsPrimitiveRoot ξ 105) (step : s * p = 105)
    (test : CycleTest n s p w) (exp : ∀ g : G, g ^ n = 1)
    (fixed : ∀ z : ℂ, ∀ x ∈ roots p, f z = f (z * x)) : average ξ w f = 1 := by
  let e : Fin p × Fin s ≃ Fin 105 := finProdFinEquiv.trans (finCongr ((mul_comm _ _).trans step))
  have hx (j : Fin p) : ξ ^ (s * j.val) ∈ roots p := by
    rw [pow_mul]
    exact letter_pow (h.pow (by decide) step.symm).pow_eq_one
  funext z
  rw [average, ← Equiv.prod_comp e, Fintype.prod_prod_type, prod_comm]
  apply prod_eq_one
  intro i _
  change (∏ j : Fin p, f (z * ξ ^ (i.val + s * j.val)) ^ w (i.val + s * j.val)) = 1
  have eq (j : Fin p) : f (z * ξ ^ (i.val + s * j.val)) = f (z * ξ ^ i.val) := by
    rw [pow_add, ← mul_assoc, ← fixed _ _ (hx j)]
  simp only [eq, prod_pow_eq_pow_sum]
  rw [pow_eq_pow_mod _ (exp _), test i, pow_zero]

private theorem average_periods (h : IsPrimitiveRoot ξ 105) (test : BaseTest n w)
    (exp : ∀ g : G, g ^ n = 1) (ho : Odd k)
    (mem : f ∈ periodGroup G (fun q => q.Prime ∧ q ∣ k)) :
    average ξ w f ∈ periodGroup G (fun q => q.Prime ∧ 11 ≤ q ∧ q ≤ k) := by
  unfold periodGroup at mem
  induction mem using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨q, ⟨qp, dv⟩, fixed⟩ := hg
    by_cases large : 11 ≤ q
    · apply period_mem (p := q) ⟨qp, large, Nat.le_of_dvd ho.pos dv⟩
      intro z x hx
      apply prod_congr rfl
      intro i _
      rw [mul_right_comm z x, ← fixed _ _ hx]
    have low := odd_ge_three qp (ho.of_dvd_nat dv)
    have small : ∀ i : Fin 11, i.val.Prime → 3 ≤ i.val →
        i.val = 3 ∨ i.val = 5 ∨ i.val = 7 := by decide
    have one : average ξ w g = 1 := by
      rcases show q = 3 ∨ q = 5 ∨ q = 7 from small ⟨q, by omega⟩ qp low with rfl | rfl | rfl
      · exact average_fixed h rfl test.1 exp fixed
      · exact average_fixed h rfl test.2.1 exp fixed
      exact average_fixed h rfl test.2.2 exp fixed
    rw [one]
    exact Subgroup.one_mem _
  | one =>
    have eq : average ξ w (1 : ℂ → G) = 1 := by funext z; simp [average]
    rw [eq]
    exact Subgroup.one_mem _
  | mul g l _ _ a b =>
    have eq : average ξ w (g * l) = average ξ w g * average ξ w l := by
      funext z
      simp only [average, Pi.mul_apply, mul_pow, prod_mul_distrib]
    rw [eq]
    exact Subgroup.mul_mem _ a b
  | inv g _ a =>
    have eq : average ξ w g⁻¹ = (average ξ w g)⁻¹ := by
      funext z
      simp only [average, Pi.inv_apply, inv_pow, prod_inv_distrib]
    rw [eq]
    exact Subgroup.inv_mem _ a

theorem average_one (h : IsPrimitiveRoot ξ 105) (test : BaseTest n w)
    (exp : ∀ g : G, g ^ n = 1) (ho : Odd k)
    (mem : f ∈ periodGroup G (fun q => q.Prime ∧ q ∣ k))
    {T : Finset ℂ} (few : T.card < 11)
    (van : ∀ z : ℂ, z ≠ 0 → z ^ 105 ∉ T → f z = 1) :
    ∏ i : Fin 105, f (ξ ^ i.val) ^ w i.val = 1 := by
  have supp (z : ℂ) (nz : z ≠ 0) (miss : z ^ 105 ∉ T) : average ξ w f z = 1 := by
    apply prod_eq_one
    intro i _
    have out : (z * ξ ^ i.val) ^ 105 ∉ T := by
      rwa [mul_pow, pow_right_comm ξ, h.pow_eq_one, one_pow, mul_one]
    rw [van _ (mul_ne_zero nz (pow_ne_zero _ (h.ne_zero (by decide)))) out, one_pow]
  simpa only [average, one_mul] using sparse_over (m := 105) (b := k) (by decide)
    (average_periods h test exp ho mem) (fun _ hi => hi) few supp one_ne_zero

end ConductorDescent.SmallNorm
