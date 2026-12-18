module

public import ConductorDescent.Statements.FreeCoordinates
import ConductorDescent.Support.RecoverPhases
import ConductorDescent.Interval.Test
import ConductorDescent.Interval.Normalization

/-!
# Rotating whole cycles

Each parameter acts on a row slot with its own integral exponent.
On a product it acts with the difference of two exponents. These
differences are constant on each cycle in the chosen lag partition.
-/

public section

namespace ConductorDescent

universe u

namespace Slot

open ConductorDescent.Interval

variable {G : Type u} {k h r s : ℕ}

theorem Partition.sum_after {I : Type u} [Fintype I] {W V : I → ℂ} {c : I → Fin h}
    (part : Partition r W c) (hr : 1 < r)
    (rot : ∀ j, ∃ w : ℂ, ‖w‖ = 1 ∧ ∀ i, c i = j → V i = w * W i) :
    ∑ i, V i = 0 := by
  let : Fintype ↥(roots r) :=
    (Set.finite_of_encard_eq_coe (encard_roots (by omega : 0 < r))).fintype
  obtain ⟨a, _, e, he⟩ := part
  rw [← e.sum_comp V, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun j _ => ?_
  obtain ⟨w, _, eq⟩ := rot j
  have hf (z : ↥(roots r)) : V (e (j, z)) = w * (a j * z.val) :=
    (eq _ (he j z).1).trans (congrArg (w * ·) (he j z).2)
  simp only [hf, ← Finset.mul_sum, roots_sum hr, mul_zero]

variable {C : Book G h} {L : LagBook G h} {X : Fin s → Values h ℤ}
variable {P : OrderedRows G} {z : Fin s → ℂ}

private theorem weighted_edge (u : ∀ i, ‖z i‖ = 1)
    (a b : ℂ) (d : Bool) (i j : Fin h) :
    a * factor X z d i * star (b * factor X z d j) =
      (∏ l, z l ^ incidenceValue (X l) (d, i, j)) * (a * star b) := by
  have nz (l) : z l ≠ 0 := fun eq => by have := u l; simp [eq] at this
  have hs : star (factor X z d j) = (factor X z d j)⁻¹ :=
    (Complex.inv_eq_conj (factor_unit u d j)).symm
  rw [star_mul, hs]
  simp only [factor, incidenceValue, zpow_sub₀ (nz _), Finset.prod_div_distrib]
  rw [div_eq_mul_inv]
  ac_rfl

variable [Group G]

private theorem moved (u : ∀ i, ‖z i‖ = 1) (t : G) (i : Option G ⊕ Option G) :
    correctedList (vary C P X z).1 (vary C P X z).2 t i =
      (∏ l, z l ^ incidenceValue (X l) (stepEdge C t i)) * correctedList P.1 P.2 t i := by
  rcases i with (_ | x) | (_ | x)
  · simp [stepEdge, incidenceValue, correctedList, completedRow]
  · exact weighted_edge u _ _ false _ _
  · simp [stepEdge, incidenceValue, correctedList, completedRow]
  · exact weighted_edge u _ _ true _ _

variable [NeZero h]

theorem rotated (T : RecordedLags r P L) (B : FreeBasis C L X)
    (u : ∀ i, ‖z i‖ = 1) (t : G) (ht : t ≠ 1) (j : Fin (2 * h)) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ ∀ i, L t i = j →
      correctedList (vary C P X z).1 (vary C P X z).2 t i =
        w * correctedList P.1 P.2 t i := by
  obtain ⟨x, rfl⟩ := (T t ht).onto j
  refine ⟨∏ l, z l ^ incidenceValue (X l) (stepEdge C t x), ?_, fun i hi => ?_⟩
  · simp [norm_prod, norm_zpow, u]
  rw [moved u]
  exact congrArg (· * _) (Finset.prod_congr rfl fun l _ => by rw [(B.1 l).2 t ht i x hi])

variable [Fintype G]

private theorem row_sum (R : Recorded k r P C) (hr : 1 < r) (B : FreeBasis C L X)
    (u : ∀ i, ‖z i‖ = 1) (b : Bool) : rowSum (row (vary C P X z) b) = -1 := by
  have rot (j : Fin h) : ∃ w : ℂ, ‖w‖ = 1 ∧ ∀ i, C b i = j →
      completedRow (row (vary C P X z) b) i = w * completedRow (row P b) i := by
    refine ⟨factor X z b j, factor_unit u b j, ?_⟩
    rintro (_ | x) rfl
    · rw [(R b).2.1, unchanged B, one_mul]
      rfl
    exact (varied b x).trans (mul_comm _ _)
  have eq := (R b).2.2.sum_after hr rot
  rw [Fintype.sum_option] at eq
  simpa [completedRow, rowSum, eq_neg_iff_add_eq_zero, add_comm] using eq

theorem varied_solution (hk : k ≠ 0) (hr : 1 < r) (R : Recorded k r P C)
    (T : RecordedLags r P L) (B : FreeBasis C L X) (u : ∀ i, ‖z i‖ = 1) :
    UnitSolution (vary C P X z) := by
  have size (x : G) (b : Bool) : ‖row (vary C P X z) b x‖ = 1 := by
    rw [varied, norm_mul, Complex.norm_eq_one_of_pow_eq_one ((R b).1 x) hk, factor_unit u,
      one_mul]
  refine ⟨fun x => ⟨size x false, size x true⟩, row_sum R hr B u false,
    row_sum R hr B u true, fun t ht => ?_⟩
  have eq := (T t ht).sum_after hr (rotated T B u t ht)
  rw [corrected_sum] at eq
  rw [add_assoc _ (1 : ℂ), one_add_one_eq_two, add_comm]
  exact eq

end Slot

end ConductorDescent
