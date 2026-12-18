module

public import ConductorDescent.Interval.SevenMarks
import ConductorDescent.Interval.SevenFourier
import ConductorDescent.Interval.PrimeInventory
import ConductorDescent.Interval.Test

/-!
# Keeping only the two marked products

For a row in the twenty-first roots and a row in the fifteenth
roots, a nontrivial seventh-root coordinate sees only the first
row. Each direction from the marked sites sees just their two terms.
-/

public section

namespace ConductorDescent.Interval.Triangles

open Boundary Finset

open scoped Classical

universe w

variable {G : Type w} [Group G] [Fintype G]
variable {A B : G → ℂ} {a b d : ℂ} {u v : G}

private theorem keep (hA : IsRow 21 A) (hB : IsRow 15 B)
    (lag : ∀ t, t ≠ 1 → autocorrelation A t + autocorrelation B t = -2)
    (t : G) (ne : t ≠ 1) (hd : d ∈ roots 7) (nd : d ≠ 1) :
    7 * (∑ x, if A x ^ 3 / A (x * t) ^ 3 = d then
      A x ^ 7 / A (x * t) ^ 7 else 0) = ∑ i, correctedList A B t i ^ 7 := by
  have pair : (A, B) ∈ legendrePairs 105 G :=
    ⟨fun x => letter_of_dvd (by decide : 21 ∣ 105) (hA x),
      fun x => letter_of_dvd (by decide : 15 ∣ 105) (hB x), lag⟩
  have h := seventh_weight (corrected_row (P := (A, B)) pair.1 pair.2.1 t)
    (corrected_zero pair ne) hd
  rw [← h, Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option]
  have l (x) : (A x * star (A (x * t))) ^ 45 = A x ^ 3 / A (x * t) ^ 3 := by
    have eq (w : ℂ) (hw : w ∈ roots 21) : w ^ 45 = w ^ 3 := by
      rw [show 45 = 21 * 2 + 3 by decide, pow_add, pow_mul, hw, one_pow, one_mul]
    rw [star_eq_inv (by decide : 21 ≠ 0) (hA _), ← div_eq_mul_inv, div_pow,
      eq _ (hA x), eq _ (hA _)]
  have r (x) : (B x * star (B (x * t))) ^ 45 = 1 := by
    rw [show 45 = 15 * 3 by decide, pow_mul, letter_product_star (hB x) (hB (x * t)), one_pow]
  have term (x) : (A x * star (A (x * t))) ^ 7 = A x ^ 7 / A (x * t) ^ 7 := by
    rw [star_eq_inv (by decide : 21 ≠ 0) (hA _), ← div_eq_mul_inv, div_pow]
  simp only [correctedList, completedRow, Sum.elim_inl, Sum.elim_inr, Option.elim_none,
    Option.elim_some, one_pow, l, r, term, Ne.symm nd, ↓reduceIte, sum_const_zero, add_zero,
    zero_add]

/-- The contribution from a marked site to a specified direction. -/
@[expose]
noncomputable def contributionAt (A : G → ℂ) (x t : G) (d : ℂ) : ℂ :=
  if A (x * t) ^ 3 = d then A x ^ 7 / A (x * t) ^ 7 else 0

theorem marked_balance (hA : IsRow 21 A) (hB : IsRow 15 B)
    (lag : ∀ t, t ≠ 1 → autocorrelation A t + autocorrelation B t = -2)
    (ha : a ^ 7 = 1) (hb : b ^ 7 = 1)
    (labels : MarkedLabels A a b) (dir : MarkedDirections a b)
    (uv : u ≠ v) (hu : A u ^ 3 = 1) (hv : A v ^ 3 = 1)
    (only : ∀ x, A x ^ 3 = 1 → x = u ∨ x = v)
    (t : G) (ne : t ≠ 1) :
    contributionAt A u t a + contributionAt A v t a =
      contributionAt A u t b + contributionAt A v t b := by
  have eq (d : ℂ) (hd : d = a ∨ d = b) :
      7 * (contributionAt A u t d + contributionAt A v t d) =
        ∑ i, correctedList A B t i ^ 7 := by
    have root : d⁻¹ ∈ roots 7 := by
      change (d⁻¹) ^ 7 = 1
      rcases hd with rfl | rfl
      · rw [inv_pow, ha, inv_one]
      · rw [inv_pow, hb, inv_one]
    have nd : d⁻¹ ≠ 1 := fun e =>
      hd.elim (fun h => dir.1 (h.symm.trans (inv_eq_one.mp e)))
        (fun h => dir.2.1 (h.symm.trans (inv_eq_one.mp e)))
    rw [← keep hA hB lag t ne root nd]
    congr 1
    let f := fun x => if A x ^ 3 / A (x * t) ^ 3 = d⁻¹ then
      A x ^ 7 / A (x * t) ^ 7 else 0
    have reduce : (∑ x ∈ ({u, v} : Finset G), f x) = ∑ x, f x := by
      apply sum_subset (subset_univ _)
      intro x _ miss
      apply ite_eq_right
      intro e
      have start := dir.2.2.2 _ _ (labels.1 x) (labels.1 (x * t))
        (hd.imp (fun h => e.trans (congrArg Inv.inv h)) (fun h => e.trans (congrArg Inv.inv h)))
      exact miss (by simpa using only x start)
    rw [← reduce, sum_pair uv]
    simp only [f, hu, hv, one_div, inv_inj, contributionAt]
  exact mul_left_cancel₀ (by norm_num : (7 : ℂ) ≠ 0)
    ((eq a (.inl rfl)).trans (eq b (.inr rfl)).symm)

end ConductorDescent.Interval.Triangles
