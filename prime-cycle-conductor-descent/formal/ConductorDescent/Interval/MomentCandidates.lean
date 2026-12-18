module

public import ConductorDescent.Interval.MomentAlgebra

/-!
# Lookup and trace checks for the marked grades

There is no additional shift at a marked grade, so only
the original entries need to be present in the table.
-/

public section

namespace ConductorDescent.Interval.Moment

universe u v

open Finset Digits Triad

/-- An occupied table entry and its recorded second moment. -/
@[expose]
def Includes (t : ℕ) (x : Data) : Prop :=
  present t x.1 = true ∧ lookup t x.1 = x.2

/-- Verify entries without additional colour shifts. -/
@[expose]
def certified (t : ℕ) (xs : List Data) : Bool :=
  xs.all fun x => present t x.1 && decide (lookup t x.1 = x.2)

theorem check {t : ℕ} {xs : List Data} {x : Data}
    (h : certified t xs = true) (m : x ∈ xs) : Includes t x := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h _ m)
  exact ⟨a, of_decide_eq_true b⟩

/-- Distinct trace values in a list of candidates. -/
@[expose]
noncomputable def traces (xs : List Data) : List K :=
  (xs.map fun x => tr x.1).eraseDups

theorem trace_mem {xs : List Data} {x : Data} (h : x ∈ xs) : tr x.1 ∈ traces xs :=
  List.mem_eraseDups.mpr (List.mem_map.mpr ⟨_,h,rfl⟩)

end ConductorDescent.Interval.Moment
