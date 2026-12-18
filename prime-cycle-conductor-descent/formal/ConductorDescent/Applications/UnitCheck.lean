module

public import ConductorDescent.Applications.PooledCatalog
public import ConductorDescent.Applications.UnitTest
public import ConductorDescent.Applications.PooledAdmissible
import ConductorDescent.Applications.PooledGood
import ConductorDescent.Applications.PooledExclusion
import ConductorDescent.Applications.PooledActual
import ConductorDescent.Applications.PlaneRead
import ConductorDescent.Applications.UnitBatch1
import ConductorDescent.Applications.UnitBatch2
import ConductorDescent.Applications.UnitBatch3
import ConductorDescent.Applications.UnitBatch4
import ConductorDescent.Applications.UnitBatch5
import ConductorDescent.Applications.UnitBatch6

/-!
# Reading the multiplier test

If all twelve attempts fail then the only possible reading
would belong to an excluded exceptional class.
-/

public section

namespace ConductorDescent.UnitLift

open Motion Pooled

variable {u v : Word} {x : List ℕ} {t : ℕ}

theorem covered_all (h : x ∈ catalog) : covered x = true := by
  have hc : catalog.all covered = true := by
    simp only [catalog, List.all_append, covered_1, covered_2, covered_3, covered_4,
      covered_5, covered_6, covered_7, covered_8, covered_9, covered_10, covered_11,
      covered_12, Bool.and_self]
  exact List.all_eq_true.mp hc x h

private theorem cumulative (h : Reading u v x t)
    (hn : ∀ d, 0 < d → d ≤ 12 → (rejected x d).testBit t = true)
    (n : ℕ) (hu : n ≤ 12) : (failures x n).testBit t = true := by
  induction n with
  | zero => exact h.valid
  | succ n ih =>
    rw [failures, Nat.testBit_and, Bool.and_eq_true]
    exact ⟨ih (by omega), hn _ (by omega) hu⟩

theorem chosen {A B ζ} (p : Presentation A B ζ u v) (h : Reading u v x t)
    (hx : x ∈ catalog) : ∃ d, 0 < d ∧ d ≤ 12 ∧ (rejected x d).testBit t ≠ true := by
  by_contra! hn
  have hs : (survivors x).testBit t = true := by
    rw [survivors, bit_omit]
    refine ⟨cumulative h hn _ le_rfl, fun he => ?_⟩
    obtain ⟨L, hl, ht⟩ := Plane.union_iff.mp he
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
    have := List.mem_range.mp hi
    let d : Fin 25 := ⟨i + 1, by omega⟩
    exact h.good p.admissible (d := d) (by simp [d, Fin.ext_iff]) ht
  have he := bit_omit.mpr ⟨hs, h.excluded p⟩
  have hg := covered_all hx
  rw [covered, beq_iff_eq] at hg
  rw [hg, Nat.zero_testBit] at he
  contradiction

end ConductorDescent.UnitLift
