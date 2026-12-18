module

public import ConductorDescent.Applications.PooledAdmissible
public import ConductorDescent.Applications.PooledCases
public import ConductorDescent.Applications.PooledCatalog
public import ConductorDescent.Applications.PooledReading
public import ConductorDescent.Applications.RowDilation
import ConductorDescent.Applications.PooledGood
import ConductorDescent.Applications.PooledClashes
import ConductorDescent.Applications.PooledChecked
import ConductorDescent.Applications.PlaneRead

/-!
# Reduction to the listed exceptions

If a presentation fails all centered lifts, every order test
retains its bit. The product constraints also retain that bit.
The finite catalog tests therefore put it in the exceptional mask.
-/

public section

namespace ConductorDescent.Pooled

variable {u v : Word} {x : List ℕ} {t : ℕ}

private theorem failure_bit (h : Reading u v x t)
    (hn : ¬ Dilation.RowLift 25 (digits u) (digits v)) (n : ℕ) (hu : n < 25) :
    (failures x (bins x) n).testBit t = true := by
  induction n with
  | zero => exact h.valid
  | succ n ih =>
    rw [failures, Nat.testBit_and, Bool.and_eq_true]
    exact ⟨ih (by omega), h.flagged hn (by omega) hu⟩

theorem Reading.candidate (h : Reading u v x t) (ha : Admissible u v)
    (hn : ¬ Dilation.RowLift 25 (digits u) (digits v)) :
    (candidates x).testBit t = true := by
  rw [candidates, bit_omit]
  refine ⟨failure_bit h hn _ (by decide), fun he => ?_⟩
  obtain ⟨L, hl, ht⟩ := Plane.union_iff.mp he
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
  have := List.mem_range.mp hi
  let d : Fin 25 := ⟨i + 1, by omega⟩
  exact h.good ha (d := d) (by simp [d, Fin.ext_iff]) ht

theorem exceptional (hr : Repeated u v) (ha : Admissible u v) (hx : Listing u v x)
    (hc : x ∈ catalog) (hn : ¬ Dilation.RowLift 25 (digits u) (digits v)) :
    ∃ t, Reading u v x t ∧ (exceptions x).testBit t = true := by
  obtain ⟨t, ht⟩ := reading hr hx
  refine ⟨t, ht, ?_⟩
  by_contra he
  have hf := bit_omit.mpr ⟨ht.candidate ha hn, he⟩
  have hg := checked hc
  rw [check, beq_iff_eq] at hg
  rw [hg, Nat.zero_testBit] at hf
  contradiction

end ConductorDescent.Pooled
