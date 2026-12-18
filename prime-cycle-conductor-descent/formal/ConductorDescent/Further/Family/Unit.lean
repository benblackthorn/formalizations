module

public import ConductorDescent.Further.Family.Primitive
public import ConductorDescent.Statements.PrimaryFamilies
import Mathlib.GroupTheory.OrderOfElement

/-!
# Injectivity on the unit circle

A collision gives a quotient whose order divides every height. For each
positive d, the d-th power map takes the unit circle onto itself.
-/

public section

namespace ConductorDescent.Further.Family

universe u

variable {G : Type u} {P : OrderedRows G} {U : SiteHeights G}

theorem unit_root {d : ℕ} (hd : 0 < d) {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ w ^ d = z := by
  have nz : z ≠ 0 := by intro e; simp [e] at hz
  have nd : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  let w := Complex.exp (Complex.log z / (d : ℂ))
  have e : w ^ d = z := by
    rw [← Complex.exp_natCast_mul, mul_div_cancel₀ _ nd, Complex.exp_log nz]
  refine ⟨w, (pow_eq_one_iff_of_nonneg (norm_nonneg w) hd.ne').mp ?_, e⟩
  rw [← norm_pow, e, hz]

private theorem order_divides {a z w : ℂ} {i : ℤ} (ha : ‖a‖ = 1) (hw : ‖w‖ = 1)
    (eq : a * z ^ i = a * w ^ i) : orderOf (z / w) ∣ i.natAbs := by
  have na : a ≠ 0 := by intro e; simp [e] at ha
  have nw : w ≠ 0 := by intro e; simp [e] at hw
  have h : (z / w) ^ i = 1 := by
    rw [div_zpow, mul_left_cancel₀ na eq, div_self (zpow_ne_zero _ nw)]
  apply orderOf_dvd_of_pow_eq_one
  rcases Int.natAbs_eq i with p | n
  · rw [p, zpow_natCast] at h
    exact h
  · rw [n, zpow_neg, zpow_natCast, inv_eq_one] at h
    exact h

theorem injective (unit : ∀ x, ‖P.1 x‖ = 1 ∧ ‖P.2 x‖ = 1)
    (prim : ∀ m : ℕ, (∀ x, m ∣ (U.1 x).natAbs) → (∀ x, m ∣ (U.2 x).natAbs) → m = 1)
    {z w : ℂ} (hw : ‖w‖ = 1) (eq : rephase P U z = rephase P U w) : z = w := by
  have nw : w ≠ 0 := by intro e; simp [e] at hw
  apply (div_eq_one_iff_eq nw).mp
  apply orderOf_eq_one_iff.mp
  exact prim _ (fun x => order_divides (unit x).1 hw (congrFun (congrArg Prod.fst eq) x))
    (fun x => order_divides (unit x).2 hw (congrFun (congrArg Prod.snd eq) x))

end ConductorDescent.Further.Family
