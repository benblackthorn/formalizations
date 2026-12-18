module

public import ConductorDescent.Interval.TimePositive
public import ConductorDescent.SmallNorm.EdgeRatios
import ConductorDescent.Interval.EndpointCycles
import ConductorDescent.Interval.LabelsMarked

/-!
# Powered partitions for the two row signs

Record the positive singleton separately. The negative row
has one short slot where the added occurrence was deleted.
-/

public section

namespace ConductorDescent.Interval.Time

universe u v

open Boundary Finset
open scoped Classical

open SmallNorm

variable {k m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}

/-- The three block sizes for a positive row. -/
@[expose]
def positiveSizes : Fin 3 → ℕ := ![1, 13, 13]

/-- The four block sizes for a negative row. -/
@[expose]
def negativeSizes : Fin 4 → ℕ := ![6, 7, 7, 7]

theorem plus_table (dv : 13 ∣ m) (h : Thirteens k A) :
    Nonempty (PowerPartition m A positiveSizes) := by
  obtain ⟨a, _, b, _, eq⟩ := h
  apply power_partition ![1, a ^ m, b ^ m]
  rw [eq, Multiset.map_add, Multiset.map_add, cycle_repeat (by decide) dv,
    cycle_repeat (by decide) dv, Fin.sum_univ_three, Multiset.map_singleton, one_pow]
  rw [add_assoc]
  rfl

theorem minus_table (hk : k ≠ 0) (dv : 7 ∣ m) (row : IsRow k A)
    (h : FourCycles k 7 (rowBag (completedRow A))) :
    Nonempty (PowerPartition m A negativeSizes) := by
  obtain ⟨M⟩ := Labels.mark (j := 3) hk (by decide : 7 ≠ 0) row
    (realize_four hk (by decide) h)
  let e := finSuccEquiv 3
  refine ⟨fun x => e.symm (M.slots.slot x), fun i => M.turn (e i) ^ m, ?_, ?_⟩
  · intro i
    simp only [Equiv.symm_apply_eq]
    have card := M.slots.card_sites (by decide) (e i)
    have size : negativeSizes i + (if e i = none then 1 else 0) = 7 := by
      have test : ∀ j, negativeSizes j + (if finSuccEquiv 3 j = none then 1 else 0) = 7 := by
        decide
      exact test i
    have result := Nat.add_right_cancel (card.trans size.symm)
    rw [← result]
    apply congrArg Finset.card
    ext x
    simp only [mem_filter, mem_univ, true_and, Slots.mem_sites]
  · intro x
    rw [Equiv.apply_symm_apply, M.rotated, mul_pow, letter_of_dvd dv (M.slots.alphabet x), one_mul]

variable [Group G] {a b : ℕ} {w : Fin a → ℕ} {w' : Fin b → ℕ}

theorem support (hk : 0 < k) (ha : IsRow k A) (hb : IsRow k B)
    (U : PowerPartition m A w) (V : PowerPartition m B w') (t : G) :
    ∀ z ∈ rowBag (correctedList A B t), z ^ m ∈ insert 1 ((edges a b).image (edgeRatio U V)) :=
  fun _ hz => cover_edges hk ha hb U V t
    (Multiset.mem_toFinset.mpr (Multiset.mem_map_of_mem _ hz))

end ConductorDescent.Interval.Time
