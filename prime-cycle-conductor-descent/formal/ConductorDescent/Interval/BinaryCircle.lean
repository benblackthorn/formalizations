module

public import ConductorDescent.Statements.HeightData
public import ConductorDescent.Statements.CyclicPairs
import ConductorDescent.Interval.HeightExamples
import ConductorDescent.Interval.Signs

/-!
# A successful pair of binary words and a failed change of sign

The two tables in the statement use signs for the letters and integers
for the site heights. Identify them with the two finite functions used
to count the corrected products.
-/

public section

namespace ConductorDescent

open ConductorDescent.Interval ConductorDescent.Interval.BinaryHeights

/-- The height test on seven sites, including the separate multiplicities. -/
theorem binary_circle :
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
  (P, V) ∉ successfulAssignments 2 (CyclicTime 7) := by
  intro Q H V a t
  have words : Q = P := printed_words
  have heights : H = U := by
    apply Prod.ext <;> exact funext (by decide +revert)
  have same : MatchesTriple triple triple := ⟨Equiv.refl _, .inl rfl⟩
  have flipped : MatchesTriple (-triple) triple := ⟨Equiv.refl _, .inr rfl⟩
  unfold V
  rw [words, heights]
  exact ⟨cycles false, cycles true, ⟨same, same⟩, success,
    counts, negative_row (cycles true), ⟨same, flipped⟩,
    reversed.1, reversed.2, contrast⟩

end ConductorDescent
