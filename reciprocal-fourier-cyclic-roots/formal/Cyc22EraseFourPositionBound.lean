module

public import Cyc22EraseFourByBranch

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Guard
open scoped BigOperators Classical
open Cyc22.Rect.Grading.Regular
open Cyc22.Rect.Grading.Over

variable {q : ℂ} {A V : Finset G} {k : Bool}

/-- Pull back both filters to the same original pair before taking either margin. -/
theorem underlying {p : Point} (mem : p ∈ original q k) :
    p ∈ losses q 11 ∧ wallIndex p = 4 := by
  unfold original at mem
  obtain ⟨h,w⟩ := Finset.mem_filter.mp mem
  refine ⟨?_,w⟩
  cases k
  · change p ∈ stationary q at h
    unfold stationary at h
    exact (Finset.mem_filter.mp h).1
  · change p ∈ moving q at h
    unfold moving at h
    exact (Finset.mem_filter.mp h).1

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Guard
end
