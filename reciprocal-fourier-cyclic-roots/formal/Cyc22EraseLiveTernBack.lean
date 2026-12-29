module

public import Cyc22EraseFixedVisit

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Tern
open scoped BigOperators Classical
open Cyc22.LengthInterface.Boundary
open LiveTwo (pullMask at_pull)

variable {X Y : Finset G}

/-- Composition of two affine gate steps. -/
@[expose] def chain (a b : Gate.Step) : Gate.Step := (a.1*b.1, a.1.val*b.2+a.2)

theorem chain_at (a b : Gate.Step) (x : G) :
    Gate.act (chain a b) x = Gate.act a (Gate.act b x) := by
  change a.1.val*b.1.val*x+(a.1.val*b.2+a.2) = a.1.val*(b.1.val*x+b.2)+a.2
  ring

theorem pull_compl (a : Gate.Step) (X : Finset G) :
    (pullMask a X)ᶜ = pullMask a Xᶜ := by
  ext x
  rw [Finset.mem_compl,at_pull,at_pull,Finset.mem_compl]

theorem back_address {a b : Gate.Step} (atMasks : Fixed.Address (pullMask a X) (pullMask b Y)) :
    Fixed.Address X Y := by
  obtain ⟨i,r,s,rows,cols⟩ := atMasks
  refine ⟨i,chain a r,chain b s,?_,?_⟩
  · intro x
    rw [chain_at,← at_pull,rows]
  · intro x
    rw [chain_at,← at_pull,cols]

theorem back_visit {a b : Gate.Step} (atMasks : Fixed.Visit (pullMask a X) (pullMask b Y)) :
    Fixed.Visit X Y := by
  unfold Fixed.Visit at atMasks
  rw [pull_compl,pull_compl] at atMasks
  rcases atMasks with east|west|dual|turned
  · exact Or.inl (back_address east)
  · exact Or.inr (Or.inl (back_address west))
  · exact Or.inr (Or.inr (Or.inl (back_address dual)))
  · exact Or.inr (Or.inr (Or.inr (back_address turned)))

theorem back_both (atMasks : Fixed.Visit Xᶜ Yᶜ) : Fixed.Visit X Y := by
  unfold Fixed.Visit at atMasks
  rw [compl_compl,compl_compl] at atMasks
  rcases atMasks with dual|turned|east|west
  · exact Or.inr (Or.inr (Or.inl dual))
  · exact Or.inr (Or.inr (Or.inr turned))
  · exact Or.inl east
  · exact Or.inr (Or.inl west)

/-- Transfer of a fixed-family visit from the normalized to the original pair. -/
abbrev Feed (X Y U V : Finset G) := Fixed.Visit U V → Fixed.Visit X Y

theorem back_pull (a b : Gate.Step) (X Y : Finset G) :
    Feed X Y (pullMask a X) (pullMask b Y) := fun h => back_visit h

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Tern
end
