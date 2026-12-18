module

public import ConductorDescent.Statements.PrimaryFamilies
public import ConductorDescent.Statements.HeightData
import ConductorDescent.Interval.Test
import ConductorDescent.Interval.Normalization

/-!
# Preserving the equations

A weight constant on every r-th power fibre is constant on each cycle. The
corrected list has two added ones at weight zero, even when its two rows use
different exponents.
-/

public section

namespace ConductorDescent.Further.Family

universe u

variable {G : Type u} {h k r L : ℕ}

open ConductorDescent.Interval

/-- The sum still vanishes after weighting each `r`th-power fibre uniformly. -/
theorem weighted_cycles {I : Type u} [Fintype I] (hr : 1 < r)
    {W : I → ℂ} (split : SplitsIntoCycles h r W) (H : I → ℤ)
    (keep : ∀ i j, W i ^ r = W j ^ r → H i = H j) (z : ℂ) :
    ∑ i, W i * z ^ H i = 0 := by
  let : Fintype ↥(roots r) :=
    (Set.finite_of_encard_eq_coe (encard_roots (by omega : 0 < r))).fintype
  obtain ⟨c, _, e, he⟩ := split
  let o : ↥(roots r) := ⟨1, one_pow r⟩
  rw [← e.sum_comp (fun i => W i * z ^ H i), Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun i _ => ?_
  have eq (a : ↥(roots r)) : H (e (i, a)) = H (e (i, o)) := by
    apply keep
    rw [he, he, mul_pow, mul_pow, a.property, o.property]
  simp only [he, eq, ← Finset.sum_mul, ← Finset.mul_sum, roots_sum hr, mul_zero, zero_mul]

variable [Fintype G]

theorem weighted_row (hr : 1 < r) {A : G → ℂ} (sp : SplitsIntoCycles h r (completedRow A))
    (U : G → ℤ) (keep : ∀ i j, completedRow A i ^ r = completedRow A j ^ r →
      i.elim 0 U = j.elim 0 U) (z : ℂ) : rowSum (fun x => A x * z ^ U x) = -1 := by
  have total := weighted_cycles hr sp (fun i => i.elim 0 U) keep z
  rw [Fintype.sum_option] at total
  simpa [completedRow, rowSum, eq_neg_iff_add_eq_zero, add_comm] using total

variable [Group G]

/-- Cycle partitions of the completed rows and all nonidentity corrected lags. -/
@[expose] def Partitions (h r : ℕ) (P : OrderedRows G) : Prop :=
  SplitsIntoCycles h r (completedRow P.1) ∧ SplitsIntoCycles h r (completedRow P.2) ∧
  ∀ t : G, t ≠ 1 → SplitsIntoCycles (2 * h) r (correctedList P.1 P.2 t)

/-- When heights are constant on the indicated power fibres, any unit parameter
preserves the row sums and pooled lag equations. -/
theorem weighted_pair (hr : 1 < r) (hk : k ≠ 0) {P : OrderedRows G}
    (rows : IsRow k P.1 ∧ IsRow k P.2) (sp : Partitions h r P)
    (U : SiteHeights G)
    (a : ∀ i j, completedRow P.1 i ^ r = completedRow P.1 j ^ r →
      i.elim 0 U.1 = j.elim 0 U.1)
    (b : ∀ i j, completedRow P.2 i ^ r = completedRow P.2 j ^ r →
      i.elim 0 U.2 = j.elim 0 U.2)
    (list : ∀ t : G, ∀ i j, correctedList P.1 P.2 t i ^ r = correctedList P.1 P.2 t j ^ r →
      heightDifference U t i = heightDifference U t j)
    (z : ℂ) (hz : ‖z‖ = 1) : UnitSolution (rephase P U z) := by
  refine ⟨fun x => ?_, weighted_row hr sp.1 U.1 a z, weighted_row hr sp.2.1 U.2 b z,
    fun t ht => ?_⟩
  · simp only [rephase, norm_mul, norm_zpow, hz,
      Complex.norm_eq_one_of_pow_eq_one (rows.1 x) hk,
      Complex.norm_eq_one_of_pow_eq_one (rows.2 x) hk, one_zpow, one_mul, and_self]
  · have eq := weighted_cycles hr (sp.2.2 t ht) (heightDifference U t) (list t) z
    simp only [← corrected_rephase P U t hz, corrected_sum] at eq
    rw [add_assoc _ (1 : ℂ), one_add_one_eq_two, add_comm]
    exact eq

end ConductorDescent.Further.Family
