module

public import ConductorDescent.Statements.CyclicPairs
public import ConductorDescent.Statements.HeightData

/-!
# A circle and a failed test on seven sites
-/

public section

namespace ConductorDescent

/-- On seven sites the two moving cycles pass the test with the stated signs.
Changing the height sign of just the second row loses balance at lag one. -/
@[expose]
def BinaryCircle : Prop :=
  let P : OrderedRows (CyclicTime 7) :=
    (fun x => ![-1, -1, 1, 1, -1, 1, -1] x.toAdd,
     fun x => ![-1, -1, 1, -1, 1, 1, -1] x.toAdd)
  let U : SiteHeights (CyclicTime 7) :=
    (fun x => ![0, 0, 1, 0, 1, 1, 1] x.toAdd,
     fun x => ![0, 1, 1, 1, 0, 1, 0] x.toAdd)
  let V : SiteHeights (CyclicTime 7) := (U.1, -U.2)
  let a : Fin 3 → ℤ := ![1, 1, 0]
  let t : CyclicTime 7 := Multiplicative.ofAdd 1
  CycleHeights 2 P.1 U.1 a ∧ CycleHeights 2 P.2 U.2 a ∧
  HeightPattern a a ∧ (P, U) ∈ successfulAssignments 2 (CyclicTime 7) ∧
  (∀ s : CyclicTime 7, s ≠ 1 → ∀ w ∈ roots 2,
    heightCount P U s (-1) w = 2 ∧ heightCount P U s 0 w = 4 ∧ heightCount P U s 1 w = 2) ∧
  CycleHeights 2 P.2 V.2 (-a) ∧ HeightPattern a (-a) ∧
  heightCount P V t (-1) 1 = 0 ∧ heightCount P V t (-1) (-1) = 4 ∧
  (P, V) ∉ successfulAssignments 2 (CyclicTime 7)

end ConductorDescent
