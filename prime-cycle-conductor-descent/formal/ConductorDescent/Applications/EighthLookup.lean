module

public import ConductorDescent.Applications.EighthDictionary
public import ConductorDescent.Applications.EighthTerms

/-!
# Certifying the proposed score sets

Each membership test uses the full list of masks for
one histogram. This avoids any assumption that the chosen
representative has the same shape.
-/

public section

namespace ConductorDescent.Pentagon.Eighth

/-- Every mask for every entry gives a score in its assigned set. -/
noncomputable def complete (ds : List (ℕ × ℕ)) :=
  ds.all fun p => masks.all fun m => (pool p.2).contains (value p.1 m)

theorem complete_dictionary : complete dictionary = true := by
  decide +kernel

theorem member {x m : ℕ} (hx : rank x ≠ 0) (hm : m ∈ masks) :
    value x m ∈ pool (rank x) := by
  rw [rank] at hx ⊢
  cases he : dictionary.find? (fun p => p.1 == x) with
  | none => rw [he] at hx; exact (hx rfl).elim
  | some p =>
    have hp := List.mem_of_find?_eq_some he
    have h := List.all_eq_true.mp (List.all_eq_true.mp complete_dictionary p hp) m hm
    have h₁ := List.find?_some he
    have hh : p.1 = x := beq_iff_eq.mp h₁
    rw [hh, List.contains_iff_mem] at h
    exact h

end ConductorDescent.Pentagon.Eighth
