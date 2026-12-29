module

public import Cyc22TinyDisparityDirect
public import Cyc22EraseSplitTen

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Tiny
open scoped BigOperators Classical

/-- N is the width-three side and W the width-five side.
    These are necessary counts, not existence assertions. -/
@[expose] def RepeatCases (N W : Finset G) : Prop :=
  ((paired N).card = 2 ∧ (paired W).card = 0) ∨
  ((paired N).card = 3 ∧ (paired W).card = 0) ∨
  ((paired N).card = 3 ∧ (paired W).card = 1)

private theorem trim {N W : Finset G} (shape : Three N W)
    (cap : (paired N).card ≤ 3)
    (far : (paired N).card + 1 < (paired W).card ∨ (paired W).card + 1 < (paired N).card) :
    Three N W ∧ RepeatCases N W := by
  have low : (paired W).card ≤ 1 := shape.2.2
  refine ⟨shape,?_⟩
  unfold RepeatCases
  have test : ∀ a : Fin 4, ∀ b : Fin 2,
      a.val + 1 < b.val ∨ b.val + 1 < a.val →
      (a.val = 2 ∧ b.val = 0) ∨ (a.val = 3 ∧ b.val = 0) ∨
        (a.val = 3 ∧ b.val = 1) := by decide
  exact test ⟨_,Nat.lt_succ_of_le cap⟩ ⟨_,Nat.lt_succ_of_le low⟩ far

variable {q : ℂ} {A V : Finset G} {x : G → ℂ}

theorem sparse_repeats (hq : IsPrimitiveRoot q 22) (nx : x ≠ 0) (law : Law (primal q) x)
    (size : V.card < 11) (one : ExactSupport x V) (two : ExactSupport (wave q x) (Aᶜ)) :
    V.card = 10 ∧
      ((Three V (Aᶜ) ∧ RepeatCases V (Aᶜ)) ∨ (Three (Aᶜ) V ∧ RepeatCases (Aᶜ) V)) := by
  obtain ⟨k,way⟩ := sparse_three (A := A) hq nx law size one two
  have cap : (paired V).card ≤ 3 ∧ (paired (Aᶜ)).card ≤ 3 := by
    rcases small_profile (A := A) hq nx law size one two with
      ⟨_,h,i⟩ | ⟨_,h,i⟩ | ⟨_,h,i⟩
    all_goals constructor <;> linarith only [h,i]
  have far : (paired V).card + 1 < (paired (Aᶜ)).card ∨
      (paired (Aᶜ)).card + 1 < (paired V).card := by
    simpa only [k,show (11 : ℕ) - 10 = 1 by decide] using
      disparity_direct (A := A) hq nx law size one two
  refine ⟨k,?_⟩
  rcases way with h | h
  · exact Or.inl (trim h cap.1 far)
  · exact Or.inr (trim h cap.2 (far.elim Or.inr Or.inl))

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Tiny
end
