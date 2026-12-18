module

public import ConductorDescent.Census24.OddPlanProposal

/-!
# Combining two blocks of palette checks
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

theorem family_split {q : ℕ} {ps : List Palette} {rs : List Record} (n : ℕ)
    (h : family q (ps.take n) (rs.take n) = true)
    (k : family q (ps.drop n) (rs.drop n) = true) : family q ps rs = true := by
  induction n generalizing ps rs with
  | zero => exact k
  | succ n ih =>
    cases ps with
    | nil => rfl
    | cons p ps =>
      cases rs with
      | nil => simp [family] at h
      | cons r rs =>
        rw [List.take_succ_cons, List.take_succ_cons, family, Bool.and_eq_true] at h
        rw [family, Bool.and_eq_true]
        exact ⟨h.1,ih h.2 k⟩

end ConductorDescent.Census24.OddLabels
