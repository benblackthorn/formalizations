module

public import ConductorDescent.Interval.Upper.SpareLabels
public import ConductorDescent.Interval.StrictCoverage
public import ConductorDescent.Interval.Upper.AxisCounts

/-!
# Summing the projected counts over the nonidentity lags
-/

public section

namespace ConductorDescent.Interval.Upper

open Boundary Further.Range

universe u

variable {k p r q h j : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
  {X Y : Multiset ℂ}

open Finset
open scoped Classical

variable {z : ℂ}
  {w : Triple k A} {v : Triple k B}

open SmallNorm

variable {m : ℕ} {D S T : Finset ℂ}

theorem spare_mass (h : Spare r D S) (q : ℕ) (X : Multiset ℂ) :
    Strict.mass q S X ≤ outside q D X := by
  let T := (X.map (· ^ q)).filter (· ∉ D)
  refine le_trans (le_of_eq ?_) (Triple.total_counts S T)
  apply sum_congr rfl
  intro z hz
  exact (Multiset.count_filter_of_pos (p := (· ∉ D)) (h z hz).2).symm

theorem constant_mass (hk : 0 < k) (cop : q.Coprime r) (size : q * r = 143)
    (cyc : Uniform k r X) (letters : AllLetters 143 X) (len : X.card = h * r)
    (s : Spare r D S) (pos : 0 < r) : Strict.mass q S X = S.card * h := by
  have eq (z : ℂ) (hz : z ∈ S) := axis_labels hk cop size cyc letters len (s z hz).1 pos
  rw [Strict.mass, sum_congr rfl eq, sum_const, smul_eq_mul]

variable [Group G]

private theorem lag_one (row : IsRow 143 A) (ne : z ≠ 1) (q : ℕ) :
    powerCount q z (products 1 A) = 0 := by
  have one (x) : A x * star (A x) = 1 := by
    rw [star_eq_inv (by decide) (row x), mul_inv_cancel₀ (letter_ne_zero (by decide) (row x))]
  simp only [products, powerCount_row, mul_one, one, one_pow, ite_eq_right ne.symm, sum_const_zero]

theorem nontrivial_lags (a : IsRow 143 A) (c : IsRow 143 B) (s : Spare r D S)
    (one : 1 ∈ D) (pos : r ≠ 0) (q : ℕ) :
    ∑ t ∈ univ.erase 1, Strict.mass q S (rowBag (correctedList A B t)) =
      ∑ z ∈ S, (links q z (rowBag A) (rowBag A) + links q z (rowBag B) (rowBag B)) := by
  simp only [Strict.mass]
  rw [sum_comm]
  apply sum_congr rfl
  intro z hz
  have ne := s.ne one hz
  have nz := letter_ne_zero pos (s z hz).1
  simp only [Time.corrected_power, ite_eq_right ne.symm, zero_add, sum_add_distrib]
  rw [← links_total (by decide) a nz, ← links_total (by decide) c nz,
    ← sum_erase_add _ (fun t => powerCount q z (products t A)) (mem_univ 1),
    ← sum_erase_add _ (fun t => powerCount q z (products t B)) (mem_univ 1),
    lag_one a ne, lag_one c ne, add_zero, add_zero]

end ConductorDescent.Interval.Upper
