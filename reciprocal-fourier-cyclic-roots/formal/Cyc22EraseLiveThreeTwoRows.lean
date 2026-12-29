module

import Cyc22EraseLiveLabels
public import Cyc22EraseLiveThreeFifth

public section

/- On the actual LiveBridge input, retain the exact repeat count and
   original primitive-root adjustment through both physical moves. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Order
open scoped BigOperators Classical
open Cyc22.LengthInterface.Boundary
variable {q : ℂ} {A V : Finset G}

theorem counted (hq : IsPrimitiveRoot q 22)
    (n : LiveBridge.Narrow q A V) (small : Split.width V = 3) :
    ∃ a b : Gate.Step, Seats (LiveTwo.pullMask a A) (LiveTwo.pullMask b V) ∧
      (doubled (LiveTwo.pullMask a A)).card = (Split.paired A).card ∧
      (doubled (LiveTwo.pullMask b V)).card = (Split.paired V).card ∧
      IsPrimitiveRoot (q ^ (a.1*b.1).val.val) 22 ∧
      Live (q ^ (a.1*b.1).val.val) (LiveTwo.pullMask a A) (LiveTwo.pullMask b V) ∧
      (Radial (q ^ (a.1*b.1).val.val) (LiveTwo.pullMask a A) (LiveTwo.pullMask b V) ↔
        Radial q A V) := by
  have src := LiveTwo.live n
  obtain ⟨d,wall⟩ := labels hq n small
  obtain ⟨a,ra,rv,one,two⟩ := LiveThree.rows A src.1
  obtain ⟨b,cv,c₀,c₁,cu⟩ := LiveThree.columns V small
  refine ⟨a,b,?_,rv,cu,Fixed.physical hq src a b⟩
  refine ⟨(LiveTwo.pull_card a A).trans src.1,(LiveTwo.pull_card b V).trans src.2.1,
    ?_,cv,⟨c₀,c₁⟩,?_,?_,?_⟩
  · rw [ra]; exact d
  · rw [cu,rv]; exact wall
  · rw [rv]; exact one
  · rw [rv]; exact two

theorem counted_again {R C : Finset G} (hq : IsPrimitiveRoot q 22)
    (seats : Seats R C) (live : Live q R C) :
    ∃ a b : Gate.Step, Ready (LiveTwo.pullMask a R) (LiveTwo.pullMask b C) ∧
      (doubled (LiveTwo.pullMask a R)).card = (doubled R).card ∧
      (doubled (LiveTwo.pullMask b C)).card = (doubled C).card ∧
      IsPrimitiveRoot (q ^ (a.1*b.1).val.val) 22 ∧
      Live (q ^ (a.1*b.1).val.val) (LiveTwo.pullMask a R) (LiveTwo.pullMask b C) ∧
      (Radial (q ^ (a.1*b.1).val.val) (LiveTwo.pullMask a R) (LiveTwo.pullMask b C) ↔
        Radial q R C) := by
  obtain ⟨a,sz,pr,pv,dy,h⟩ := rows seats
  obtain ⟨b,n,u,f,g,k⟩ := columns seats
  refine ⟨a,b,⟨?_,h,k⟩,pr,u,Fixed.physical hq live a b⟩
  refine ⟨(LiveTwo.pull_card a R).trans seats.row,(LiveTwo.pull_card b C).trans seats.col,
    ?_,n,⟨f,g⟩,?_,pv,dy⟩
  · rw [sz]; exact seats.wide
  · rw [u,pr]; exact seats.branch

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Order
end
