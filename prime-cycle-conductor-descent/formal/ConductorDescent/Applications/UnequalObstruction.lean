module

public import ConductorDescent.Applications.UnequalAffine
public import ConductorDescent.Applications.UnequalOpen

/-!
# Only five or fifteen sites can remain

The common-mask and directed tests leave an explicitly
located signed difference. The indicated canonical frame
retains both the possible common sites and the outer signs.
-/

public section

namespace ConductorDescent.Unequal

open Triples OddCatalog
open Progression (Coeffs)

/-- Data at a remaining address of the signed-mask list. -/
structure Remaining (i : ℕ) (A X Z : Part) (u v : Coeffs) : Prop where
  address : i < 124000
  record : item i = (A, X \ Z, Z \ X)
  reduced : Reduced A
  data : Frame A X Z u v
  size : X.card = 5 ∨ X.card = 15

variable {A X Z : Part} {u v : Coeffs}

theorem Frame.remaining (h : Frame A X Z u v) :
    (X.card = 5 ∨ X.card = 15) ∧
    ∃ a b : ZMod 29, a ≠ 0 ∧ ∃ i, Remaining i (pull a b A) (pull a b X) (pull a b Z)
      (reindex a b u) (reindex a b v) := by
  obtain ⟨a, b, ha, hs, hr⟩ := h.canonical
  have hx := hr.not_ten hs
  have he : (pull a b X).card = 5 ∨ (pull a b X).card = 15 :=
    hr.size.imp_right (fun h' => h'.resolve_left hx)
  obtain ⟨i, hi, hi'⟩ := hr.record hs
  exact ⟨by rwa [pull_card ha] at he, a, b, ha, i, hi, hi', hs, hr, he⟩

end ConductorDescent.Unequal
