module

public import Cyc22EraseLiveThreeDecode

public section

/- The two obligations below are not inputs saying the scalar is nonzero:
   one is a finite integral test at explicit keys, the other a line exclusion. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree
open scoped BigOperators Classical
open Cyc22.LengthInterface.Boundary

/-- Realization by a triple-family configuration after two independent pullbacks. -/
@[expose] def Hit (X Y : Finset G) : Prop :=
  ∃ (i : Triple.Index) (a b : Gate.Step),
    LiveTwo.pullMask a X = Triple.A i ∧ LiveTwo.pullMask b Y = Triple.V i

/-- Triple-family visit of the given pair or its simultaneous complement. -/
@[expose] def Located (X Y : Finset G) : Prop := Hit X Y ∨ Hit Xᶜ Yᶜ

theorem visit {R C : Finset G} (h : Located R C) : Fixed.Visit R C := by
  rcases h with ⟨i,a,b,e,f⟩ | ⟨i,a,b,e,f⟩
  · exact Or.inl (Fixed.from_pull (.inr (.inl i)) a b e f)
  · exact Or.inr (Or.inr (Or.inl (Fixed.from_pull (.inr (.inl i)) a b e f)))

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree
end
