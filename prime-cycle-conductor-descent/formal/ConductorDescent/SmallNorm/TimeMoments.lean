module

public import ConductorDescent.Boundary.Shortage
public import ConductorDescent.Statements.Cycles
import ConductorDescent.SmallNorm.EdgeRatios
import ConductorDescent.Interval.Realization
import ConductorDescent.Interval.Test

/-!
# The product of the lags at one ratio

Use multiplicative notation for the abelian group of sites. In the
product of the lags giving a fixed ratio, target positions occur in
the numerator and starting positions in the denominator. This first
moment can therefore be read from one row and its bag of letters.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary ConductorDescent.Interval Finset

universe u

variable {k : ℕ} {G : Type u} [CommGroup G] [Fintype G] {A B : G → ℂ} {z : ℂ}

/-- Multiply each position by itself once for every partner in X. -/
@[expose]
noncomputable def targets (A : G → ℂ) (X : Multiset ℂ) (z : ℂ) : G :=
  ∏ i, i ^ X.count (z * A i)

/-- The time moment relative to X. -/
@[expose]
noncomputable def moment (A : G → ℂ) (X : Multiset ℂ) (z : ℂ) : G :=
  targets A X z / targets A X z⁻¹

theorem targets_add (A : G → ℂ) (X Y : Multiset ℂ) (z : ℂ) :
    targets A (X + Y) z = targets A X z * targets A Y z := by
  simp only [targets, Multiset.count_add, pow_add, prod_mul_distrib]

theorem moment_add (A : G → ℂ) (X Y : Multiset ℂ) (z : ℂ) :
    moment A (X + Y) z = moment A X z * moment A Y z := by
  simp only [moment, targets_add, div_mul_div_comm]

omit [Fintype G] in
private theorem by_position {I : Type*} [Fintype I] (W : I → ℂ) (z : ℂ) (t : G) :
    t ^ (rowBag W).count z = ∏ i, if W i = z then t else 1 := by
  rw [count_rowBag, occurrences, ← prod_const, prod_filter]

private theorem change_site (hk : 0 < k) (row : IsRow k A) (z : ℂ) (x : G) :
    (∏ t, if A x * star (A (x * t)) = z then t else 1) =
      ∏ y, if A x = z * A y then x⁻¹ * y else 1 := by
  rw [← Equiv.prod_comp (Equiv.mulLeft x) (fun y => if A x = z * A y then x⁻¹ * y else 1)]
  apply prod_congr rfl
  intro t _
  simp only [Equiv.coe_mulLeft, inv_mul_cancel_left, star_eq_inv hk.ne' (row _),
    ← div_eq_mul_inv, div_eq_iff (letter_ne_zero hk.ne' (row _))]

private theorem by_pairs (hk : 0 < k) (row : IsRow k A) (nz : z ≠ 0) :
    ∏ t, t ^ (products t A).count z = moment A (rowBag A) z := by
  have split (x y : G) :
      (if A x = z * A y then x⁻¹ * y else 1) =
        (if A x = z * A y then y else 1) / (if A y = z⁻¹ * A x then x else 1) := by
    simp only [inv_mul_eq_iff_eq_mul₀ nz, eq_comm (a := A y), div_eq_mul_inv]
    split <;> simp [mul_comm]
  simp only [products, by_position]
  rw [prod_comm]
  simp only [change_site hk row z, split, prod_div_distrib, moment, targets, by_position]
  rw [prod_comm (f := fun x y => if A x = z * A y then y else 1)]

private theorem correction (G : Type u) [CommGroup G] [Fintype G] :
    ∏ t : G, t ^ 2 = 1 := by
  have inv : (∏ t : G, t)⁻¹ = ∏ t : G, t := by
    rw [← prod_inv_distrib]
    exact Equiv.prod_comp (Equiv.inv G) (fun t => t)
  rw [prod_pow]
  exact (pow_two _).trans ((congrArg ((∏ t : G, t) * ·) inv.symm).trans (mul_inv_cancel _))

/-- The corrections have no net effect since the product of the
squares of all group elements equals one. -/
theorem pair_moment (hk : 0 < k) (hA : IsRow k A) (hB : IsRow k B)
    (z : ℂ) :
    (∏ t, t ^ (rowBag (correctedList A B t)).count z) =
      moment A (rowBag A) z * moment B (rowBag B) z := by
  by_cases nz : z = 0
  · subst z
    have count (t : G) : (rowBag (correctedList A B t)).count 0 = 0 := by
      have legal := letters_rowBag _ (corrected_row (P := (A, B)) hA hB t)
      exact Multiset.count_eq_zero.mpr fun h => letter_ne_zero hk.ne' (legal 0 h) rfl
    simp [count, moment]
  by_cases e : z = 1
  · subst z
    have count (t : G) : (rowBag (correctedList A B t)).count 1 =
        2 + (products t A).count 1 + (products t B).count 1 := by
      simpa [powerCount] using corrected_count 1 A B t
    simp only [count, pow_add, prod_mul_distrib, by_pairs hk hA nz, by_pairs hk hB nz,
      correction, one_mul]
  have count (t : G) : (rowBag (correctedList A B t)).count z =
      (products t A).count z + (products t B).count z := by
    simpa [powerCount] using away_count (m := 1) (A := A) (B := B) e t
  simp only [count, pow_add, prod_mul_distrib, by_pairs hk hA nz, by_pairs hk hB nz]

end ConductorDescent.SmallNorm
