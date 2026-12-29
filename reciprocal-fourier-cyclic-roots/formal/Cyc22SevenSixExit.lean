module

public import Cyc22SevenThreeSlices
import Cyc22PaleyEightNoSpareSixSplit

/-!
# The three physical six-majority obligations

Do not turn the upper bound on possible centered candidates into a count.
Both zero-overlap column branches require a positive parent, not an inequality.
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne

open Legendre.Kary.Signed.Laurent.FourierNewton

variable (q : C22ProjectiveRoot)

/-- A genuine additional column on the same physical row mask. -/
abbrev ExtendSix (u : ℕ) : Prop :=
  ∀ {U V : Shore}, (U,V) ∈ positiveSites q 8 9 → majority U = 6 →
    doubles U = u → doubles V = 0 →
    ∃ W, V ⊆ W ∧ (U,W) ∈ positiveSites q 8 10

/-- Exclusion of one doubled column key for six-majority rows with two repeats. -/
abbrev NoSixRepeated : Prop :=
  ∀ {U V : Shore}, (U,V) ∈ positiveSites q 8 9 →
    majority U = 6 → doubles U = 2 → doubles V ≠ 1

theorem six_empty (one : ExtendSix q 1) (two : ExtendSix q 2)
    (miss : NoSixRepeated q) : sixLeft q = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  rintro ⟨U,V⟩ h
  rw [sixLeft, Finset.mem_filter] at h
  obtain ⟨p, hn⟩ := Finset.mem_sdiff.mp h.1
  have h9 : V.card = 9 := by
    rw [positiveSites, Finset.mem_filter] at p
    exact (mem_shape.mp p.1).2
  apply hn
  apply (EightField.deleted_iff q).mpr
  refine ⟨h9, ?_⟩
  rcases (EightField.NoSpare.six_split p h.2).2 with
    ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exact one p h.2 hu hv
  · exact two p h.2 hu (hv.resolve_right (miss p h.2 hu))

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne
end
