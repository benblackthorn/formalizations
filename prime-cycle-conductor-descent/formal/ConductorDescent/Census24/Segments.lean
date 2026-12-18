module

public import ConductorDescent.Census24.Runs

/-!
# Joining adjacent comparisons

A packet sequence can be checked in sections. The only omitted
comparison is the one from the last packet of the first section
to the first packet of the second.
-/

public section

namespace ConductorDescent.Census24

open Census Finset
open scoped Classical

/-- Test the comparison between two sections. -/
@[expose]
def seam (r : Rule) (ps qs : Packets) : Bool :=
  match ps.getLast? with
  | none => true
  | some p => boundary r p.2 qs

variable {r : Rule} {ps qs : Packets}

theorem passes_append (h : passes r ps = true) (k : passes r qs = true)
    (hs : seam r ps qs = true) : passes r (ps ++ qs) = true := by
  induction ps with
  | nil => exact k
  | cons p ps ih =>
    simp only [passes, Bool.and_eq_true] at h
    rw [List.cons_append, passes, Bool.and_eq_true, Bool.and_eq_true]
    cases ps with
    | nil => exact ⟨⟨h.1.1,hs⟩,k⟩
    | cons q ps => exact ⟨h.1,ih h.2 hs⟩

theorem passes_prefix {a b : ℕ} (h : passes r ((ps.drop a).take b) = true)
    (k : passes r (ps.drop (a+b)) = true)
    (hs : seam r ((ps.drop a).take b) (ps.drop (a+b)) = true) :
    passes r (ps.drop a) = true := by
  have he := passes_append h k hs
  rwa [← List.drop_drop, List.take_append_drop] at he

end ConductorDescent.Census24
