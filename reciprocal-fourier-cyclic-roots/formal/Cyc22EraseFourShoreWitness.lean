module

public import Cyc22EraseFourKernel

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Shore
open scoped Classical
open ThirtyOne.Sound ThirtyOne.Short

variable {q : ℂ} {A V : Finset G} {f : G → ℂ}

/-- Existence of a null witness for the given supports. -/
@[expose] def Hit (q : ℂ) (A V : Finset G) : Prop := ∃ f, Null q A V f

/-- true: an original selected column can be deleted; false: an original
absent row can be inserted. Neither case changes the primitive root. -/
@[expose] def Mark (q : ℂ) (A V : Finset G) (d : Bool) (i : G) : Prop :=
  if d then i ∈ V ∧ Hit q A (V.erase i) else i ∉ A ∧ Hit q (insert i A) V

theorem mark_iff (d : Bool) (i : G) :
    Mark q A V d i ↔ ∃ f, Null q A V f ∧
      (if d then i ∈ V ∧ f i = 0 else i ∉ A ∧ atRow q f i = 0) := by
  cases d
  · change (i ∉ A ∧ Hit q (insert i A) V) ↔ ∃ f, Null q A V f ∧ i ∉ A ∧ atRow q f i = 0
    constructor
    · rintro ⟨hi,f,z⟩
      exact ⟨f, ⟨z.active,z.off,fun j hj => z.ann j (Finset.mem_insert_of_mem hj)⟩,
        hi,z.ann i (Finset.mem_insert_self _ _)⟩
    · rintro ⟨f,z,hi,e⟩
      refine ⟨hi,f,z.active,z.off,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|h
      · exact e
      · exact z.ann j h
  · change (i ∈ V ∧ Hit q A (V.erase i)) ↔ ∃ f, Null q A V f ∧ i ∈ V ∧ f i = 0
    constructor
    · rintro ⟨hi,f,z⟩
      exact ⟨f, ⟨z.active,fun j hj => z.off j (fun m => hj (Finset.mem_erase.mp m).2),z.ann⟩,
        hi,z.off i (by simp)⟩
    · rintro ⟨f,z,hi,e⟩
      refine ⟨hi,f,z.active,?_,z.ann⟩
      intro j hj
      by_cases k : j = i
      · rw [k,e]
      · exact z.off j (fun m => hj (Finset.mem_erase.mpr ⟨k,m⟩))

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Shore
