module

public import Cyc22EraseLiveTwinShiftA
public import Cyc22EraseLiveTwinShiftB
public import Cyc22EraseLiveTwinShiftC
public import Cyc22EraseLiveTwinMiddleA
public import Cyc22EraseLiveTwinMiddleB

public import Cyc22EraseLiveTernCover

public section

open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Frame
  renaming K → Rim

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Twin
open scoped BigOperators Classical
open Split (width)

theorem zero : ∀ n c, Panel (0,n) c := by
  intro n
  rcases (by decide : ∀ x : Fin 3, x=0 ∨ x=1 ∨ x=2) n with rfl|rfl|rfl
  · exact shifted0
  · exact shifted1
  · exact shifted2

theorem centered : ∀ a n, Panel (a,n) 0 := by
  intro a n
  have rows : ∀ k : Rim, k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨
      k=8 ∨ k=9 ∨ k=10 := by decide
  rcases rows a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact zero n 0
  · exact centered1 n
  · exact centered2 n
  · exact centered3 n
  · exact centered4 n
  · exact centered5 n
  · exact centered6 n
  · exact centered7 n
  · exact centered8 n
  · exact centered9 n
  · exact centered10 n

theorem classified : All := by
  rintro ⟨a,n⟩ i j d c choice
  change a = 0 ∨ c = 0 at choice
  rcases choice with rfl|rfl
  · exact zero n c i j d
  · exact centered a n i j d

variable {q : ℂ} {X Y : Finset G}

theorem joined (hq : IsPrimitiveRoot q 22) (live : Live q X Y)
    (wide : width X = 5) (short : width Y = 4) (two : (Split.paired X).card = 2)
    (rest : (Split.paired Y).card=1 ∨ (Split.paired Y).card=3 ∨ (Split.paired Y).card=4) :
    (Split.paired Y).card = 4 ∧ Fixed.Visit X Y :=
  cost hq live wide short two rest classified

theorem at_four (hq : IsPrimitiveRoot q 22) (n : LiveBridge.Narrow q X Y)
    (short : width Y = 4) : Fixed.Visit X Y := by
  rcases Tern.after_tern hq n short with seen|⟨live,wide,two,rest,_⟩
  · exact seen
  · exact (joined hq live wide short two rest).2

theorem test_four (hq : IsPrimitiveRoot q 22) (n : LiveBridge.Narrow q X Y)
    (short : width Y = 4) : LiveBridge.Test q X Y :=
  Fixed.test_visit hq n (at_four hq n short)

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Twin
end
