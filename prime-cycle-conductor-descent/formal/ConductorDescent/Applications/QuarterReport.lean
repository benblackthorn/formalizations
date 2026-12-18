module

public import ConductorDescent.Applications.QuarterFinish

/-!
# Checking the retained records

For each marked entry check its side, its real score and
its skew score. The two lists separate the sides so that
only the cross comparisons need to be tested.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels Scalar
open Packed renaming Triple → Datum

/-- The two records and the remaining orientation bit. -/
abbrev Request := ℕ × ℕ × Bool

/-- Record numbers and their two scores from each side, followed by the requested comparisons. -/
abbrev Report := List Datum × List Datum × List Request

/-- All the report numbers in one list. -/
@[expose]
def numbers (h : Report) := (h.1 ++ h.2.1).map Prod.fst

/-- Compute the skew term once for each triple of indices. -/
@[expose]
noncomputable def cross (g : Group) (r : ℕ) :=
  atIndex (fun i => atIndex (fun a => atIndex (fun b =>
    skewValue (host g i) a b) (second r)) (first r)) (place r)

/-- Verify the side and the scores of one record. -/
@[expose]
noncomputable def correct (g : Group) (ds : Book) (b : Bool) (d : Datum) :=
  decide (d.1 < pivot g) == b && score g ds d.1 == d.2.1 && cross g d.1 == d.2.2

/-- Required properties of a valid report. -/
structure Exact (g : Group) (ds : Book) (b : Bool) (d : Datum) : Prop where
  side : decide (d.1 < pivot g) = b
  real : score g ds d.1 = d.2.1
  imag : skew g d.1 = d.2.2

variable {g : Group} {ds : Book} {h : Report} {r : ℕ}

private theorem exact_record {b : Bool} {d : Datum} (he : correct g ds b d = true) :
    Exact g ds b d := by
  simp only [correct, cross, atIndex_eq, Bool.and_eq_true, beq_iff_eq] at he
  exact ⟨he.1.1,he.1.2,he.2⟩

theorem find_record (hl : h.1.all (correct g ds true) = true)
    (hr : h.2.1.all (correct g ds false) = true) (hm : r ∈ numbers h) :
    ∃ d, d.1 = r ∧ ((d ∈ h.1 ∧ Exact g ds true d) ∨
      (d ∈ h.2.1 ∧ Exact g ds false d)) := by
  rw [List.all_eq_true] at hl hr
  obtain ⟨d,hd,he⟩ := List.mem_map.mp hm
  refine ⟨d,he,?_⟩
  rcases List.mem_append.mp hd with hd | hd
  · exact Or.inl ⟨hd,exact_record (hl d hd)⟩
  exact Or.inr ⟨hd,exact_record (hr d hd)⟩

end ConductorDescent.Pentagon.Quarter
