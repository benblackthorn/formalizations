module

public import BHP12ClockLifts
public import BHP12ClockImage
public import Mathlib.SetTheory.Cardinal.Finite

import BHP12ClockTotal
import BHP12ClockFaithful

public section

/- The original 625-slot word actions, before any comparison to matrices.
   The two choices disappear because the word equality relations agree. -/
noncomputable section
namespace Butson.DirectionLaw.Exceptional.Words.Sync

private theorem hasWord (p : ↥(Set.range oldRun)) : ∃ xs, oldRun xs = p.val :=
  p.property

/-- Choose a word realizing an element of the original permutation image. -/
private def wordOf (p : ↥(Set.range oldRun)) : List Letter :=
  Classical.choose (hasWord p)

private theorem wordOf_spec (p : ↥(Set.range oldRun)) : oldRun (wordOf p) = p.val :=
  Classical.choose_spec (hasWord p)

/-- Choose a word with the prescribed displacement and local actions. -/
private def liftRecord (g : G) : List Letter := Classical.choose (record_onto g)

private theorem liftRecord_spec (g : G) : record (liftRecord g) = g :=
  Classical.choose_spec (record_onto g)

/-- Equivalence between the original word transformations and their synchronized records. -/
def originalEquiv : ↥(Set.range oldRun) ≃ G where
  toFun p := record (wordOf p)
  invFun g := ⟨oldRun (liftRecord g), liftRecord g, rfl⟩
  left_inv p := by
    apply Subtype.ext
    exact ((record_iff (liftRecord (record (wordOf p))) (wordOf p)).mpr
      (liftRecord_spec (record (wordOf p)))).trans (wordOf_spec p)
  right_inv g := by
    let p : ↥(Set.range oldRun) := ⟨oldRun (liftRecord g), liftRecord g, rfl⟩
    exact ((record_iff (wordOf p) (liftRecord g)).mp (wordOf_spec p)).trans
      (liftRecord_spec g)

theorem original_size : Nat.card ↥(Set.range oldRun) = 6635520 :=
  (Nat.card_congr originalEquiv).trans exact_size

end Butson.DirectionLaw.Exceptional.Words.Sync
