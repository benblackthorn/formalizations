module

public import Cyc22EraseLiveTernBandA
public import Cyc22EraseLiveTernBandB
public import Cyc22EraseLiveTernBandC
public import Cyc22EraseLiveTernBandD

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Tern
open scoped BigOperators Classical
open Split (width)

variable {q : ℂ} {X Y : Finset G}

theorem all_cases : ∀ (a : Ticket) (i j : Fin 4) (d : Key), testAt a i j d := by
  rintro ⟨x,n⟩
  rcases (by decide : ∀ s : Fin 4, s=0 ∨ s=1 ∨ s=2 ∨ s=3) x with rfl|rfl|rfl|rfl
  · exact bandA n
  · exact bandB n
  · exact bandC n
  · exact bandD n

theorem on_three (hq : IsPrimitiveRoot q 22) (n : LiveBridge.Narrow q X Y)
    (short : width Y = 4) (three : (Split.paired X).card = 3) : Fixed.Visit X Y := by
  obtain ⟨live,wide,_,rest⟩ := after_thirteen hq n short
  rcases rest with left|right
  · have c := left.1
    exact ((by decide : (2:ℕ) ≠ 3) (c.symm.trans three)).elim
  exact visit_if hq live wide short three right.2 all_cases

theorem after_tern (hq : IsPrimitiveRoot q 22) (n : LiveBridge.Narrow q X Y)
    (short : width Y = 4) : Fixed.Visit X Y ∨
    (Live q X Y ∧ width X = 5 ∧ (Split.paired X).card = 2 ∧
      ((Split.paired Y).card = 1 ∨ (Split.paired Y).card = 3 ∨ (Split.paired Y).card = 4) ∧
      (X,Y) ∈ motionCell q (4,5,(Split.paired Y).card,2)) := by
  obtain ⟨live,wide,mem,rest⟩ := after_thirteen hq n short
  rcases rest with small|large
  · rw [small.1] at mem
    exact Or.inr ⟨live,wide,small.1,small.2,mem⟩
  · exact Or.inl (on_three hq n short large.1)

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Tern
end
