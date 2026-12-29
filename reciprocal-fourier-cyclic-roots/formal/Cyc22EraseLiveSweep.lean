module

public import Cyc22EraseLiveGateTest

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Deck
open scoped BigOperators Classical

private theorem four : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide

private theorem desk0 : ∀ (i j : Fin 4) (d : Key), GateTest 0 i j d := by
  have part0 : ∀ (j : Fin 4) (d : Key), GateTest 0 0 j d := by decide
  have part1 : ∀ (j : Fin 4) (d : Key), GateTest 0 1 j d := by decide
  have part2 : ∀ (j : Fin 4) (d : Key), GateTest 0 2 j d := by decide
  have part3 : ∀ (j : Fin 4) (d : Key), GateTest 0 3 j d := by decide
  intro i
  rcases four i with rfl|rfl|rfl|rfl
  · exact part0
  · exact part1
  · exact part2
  · exact part3

private theorem desk1 : ∀ (i j : Fin 4) (d : Key), GateTest 1 i j d := by
  have part0 : ∀ (j : Fin 4) (d : Key), GateTest 1 0 j d := by decide
  have part1 : ∀ (j : Fin 4) (d : Key), GateTest 1 1 j d := by decide
  have part2 : ∀ (j : Fin 4) (d : Key), GateTest 1 2 j d := by decide
  have part3 : ∀ (j : Fin 4) (d : Key), GateTest 1 3 j d := by decide
  intro i
  rcases four i with rfl|rfl|rfl|rfl
  · exact part0
  · exact part1
  · exact part2
  · exact part3

private theorem desk2 : ∀ (i j : Fin 4) (d : Key), GateTest 2 i j d := by
  have part0 : ∀ (j : Fin 4) (d : Key), GateTest 2 0 j d := by decide
  have part1 : ∀ (j : Fin 4) (d : Key), GateTest 2 1 j d := by decide
  have part2 : ∀ (j : Fin 4) (d : Key), GateTest 2 2 j d := by decide
  have part3 : ∀ (j : Fin 4) (d : Key), GateTest 2 3 j d := by decide
  intro i
  rcases four i with rfl|rfl|rfl|rfl
  · exact part0
  · exact part1
  · exact part2
  · exact part3

private theorem desk3 : ∀ (i j : Fin 4) (d : Key), GateTest 3 i j d := by
  have part0 : ∀ (j : Fin 4) (d : Key), GateTest 3 0 j d := by decide
  have part1 : ∀ (j : Fin 4) (d : Key), GateTest 3 1 j d := by decide
  have part2 : ∀ (j : Fin 4) (d : Key), GateTest 3 2 j d := by decide
  have part3 : ∀ (j : Fin 4) (d : Key), GateTest 3 3 j d := by decide
  intro i
  rcases four i with rfl|rfl|rfl|rfl
  · exact part0
  · exact part1
  · exact part2
  · exact part3

private theorem desk4 : ∀ (i j : Fin 4) (d : Key), GateTest 4 i j d := by
  have part0 : ∀ (j : Fin 4) (d : Key), GateTest 4 0 j d := by decide
  have part1 : ∀ (j : Fin 4) (d : Key), GateTest 4 1 j d := by decide
  have part2 : ∀ (j : Fin 4) (d : Key), GateTest 4 2 j d := by decide
  have part3 : ∀ (j : Fin 4) (d : Key), GateTest 4 3 j d := by decide
  intro i
  rcases four i with rfl|rfl|rfl|rfl
  · exact part0
  · exact part1
  · exact part2
  · exact part3

theorem desk : ∀ (n : Fin 5) (i j : Fin 4) (d : Key), GateTest n i j d := by
  intro n
  have five : ∀ k : Fin 5, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by decide
  rcases five n with rfl|rfl|rfl|rfl|rfl
  · exact desk0
  · exact desk1
  · exact desk2
  · exact desk3
  · exact desk4

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Deck
end
