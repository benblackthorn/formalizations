module

public import ConductorDescent.Census24.OddLocalProposal

/-!
# Combining the inventory checks for one prime

A single record contains the scale and sign instructions on the
normalized palettes and one table of local cuts per retained
palette. Only the displayed inventory pairs need further tests.
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset
open Packed renaming Group → Template

/-- Retained palettes, palette instructions and row-pair records. -/
abbrev Plan := List Palette × ℕ × List Record

/-- All decoded inventory pairs remaining after the local cuts. -/
@[expose]
def outputs (c : Plan) : List Template := c.2.2.flatMap Prod.snd

/-- Each palette has one valid scan of its template table. -/
@[expose]
noncomputable def family (q : ℕ) : List Palette → List Record → Bool
  | [], _ => true
  | _::_, [] => false
  | p::ps, r::rs =>
    decide p.Nodup && scan q p (table p.length) r.1 r.2 && family q ps rs

/-- Complete inventory test at an odd prime. -/
@[expose]
noncomputable def accepts (q : ℕ) (c : Plan) : Bool :=
  screen q c.1 (palettes q) c.2.1 && family q c.1 c.2.2

variable {q : ℕ} [Fact q.Prime] {ps : List Palette} {rs : List Record}

private theorem family_clear (hq : q.Coprime 5) (hn : 2 < q) (hc : Criterion 2)
    (h : family q ps rs = true) (he : NoInventory q (rs.flatMap Prod.snd)) :
    ∀ p ∈ ps, ¬ Uses q p := by
  induction ps generalizing rs with
  | nil => simp
  | cons p ps ih =>
    cases rs with
    | nil => simp [family] at h
    | cons r rs =>
      rw [family, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rw [List.flatMap_cons] at he
      exact List.forall_mem_cons.mpr
        ⟨excluded hq hn hc h.1.1 h.1.2 (fun t ht => he t (List.mem_append_left _ ht)),
          ih h.2 (fun t ht => he t (List.mem_append_right _ ht))⟩

theorem inventory {c : Plan} (hq : q.Coprime 5) (hn : 2 < q) (hc : Criterion 2)
    (h : accepts q c = true) (he : NoInventory q (outputs c)) : PureAt q := by
  rw [accepts, Bool.and_eq_true] at h
  exact pure_of_screen hq hn hc h.1 (family_clear hq hn hc h.2 he)

theorem no_inventory {c : Plan} (hq : q.Coprime 5) (hn : 2 < q) (hc : Criterion 2)
    (h : accepts q c = true) (he : outputs c = []) : PureAt q :=
  inventory hq hn hc h (by rw [he]; simp [NoInventory])

end ConductorDescent.Census24.OddLabels
