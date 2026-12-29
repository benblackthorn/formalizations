module

public import Cyc22EraseLiveThreeParity

public section

/- Common triple: one short test for each possible smaller missed row
   and each of the two actual orbits of the normalized column triple.
   No row-mask search. Signs are reduced only after the integer equality. -/
open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Parity
open scoped BigOperators Classical

/-- Existence of a count differing in parity from the zero coefficient for each larger key. -/
@[expose] def SplitDigit (y u : Axis) : Prop :=
  ∀ v : Axis, u.val < v.val → ∃ k : Axis, count y (u,v) k % 2 ≠ count y (u,v) 0 % 2

private theorem at22 : SplitDigit 2 2 := by unfold SplitDigit; decide
private theorem at23 : SplitDigit 2 3 := by unfold SplitDigit; decide
private theorem at24 : SplitDigit 2 4 := by unfold SplitDigit; decide
private theorem at25 : SplitDigit 2 5 := by unfold SplitDigit; decide
private theorem at26 : SplitDigit 2 6 := by unfold SplitDigit; decide
private theorem at27 : SplitDigit 2 7 := by unfold SplitDigit; decide
private theorem at28 : SplitDigit 2 8 := by unfold SplitDigit; decide
private theorem at29 : SplitDigit 2 9 := by unfold SplitDigit; decide

private theorem at32 : SplitDigit 3 2 := by unfold SplitDigit; decide
private theorem at33 : SplitDigit 3 3 := by unfold SplitDigit; decide
private theorem at34 : SplitDigit 3 4 := by unfold SplitDigit; decide
private theorem at35 : SplitDigit 3 5 := by unfold SplitDigit; decide
private theorem at36 : SplitDigit 3 6 := by unfold SplitDigit; decide
private theorem at37 : SplitDigit 3 7 := by unfold SplitDigit; decide
private theorem at38 : SplitDigit 3 8 := by unfold SplitDigit; decide
private theorem at39 : SplitDigit 3 9 := by unfold SplitDigit; decide

theorem split_digit {y u v : Axis} (order : u.val < v.val)
    (shape : y = 2 ∨ y = 3) (x : u ≠ 0) (w : u ≠ 1) :
    ∃ k : Axis, count y (u,v) k % 2 ≠ count y (u,v) 0 % 2 := by
  have key : ∀ a b : Axis, a.val < b.val → a ≠ 0 → a ≠ 1 →
      a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 := by decide
  have h := key u v order x w
  rcases shape with rfl|rfl
  · rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact at22 v order
    · exact at23 v order
    · exact at24 v order
    · exact at25 v order
    · exact at26 v order
    · exact at27 v order
    · exact at28 v order
    · exact at29 v order
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact at32 v order
  · exact at33 v order
  · exact at34 v order
  · exact at35 v order
  · exact at36 v order
  · exact at37 v order
  · exact at38 v order
  · exact at39 v order

theorem no_three {r : Dyad} {M : Finset Axis} {y : Axis} {s : Triad}
    (shape : y = 2 ∨ y = 3) (order : r.1.val < r.2.val) (ord : Order.Rise s)
    (l : Legal r M y s) (flat : First.flat (stroke P r (I y) s M))
    (n : (Triple.triple (I y) ∩ Triple.triple s).card = 3) : False := by
  have e := middle l.first l.last ord n
  have mem : r.1 ∈ Triple.pair r := by simp [Triple.pair]
  have out : r.1 ∉ Triple.pair P := fun h => Finset.disjoint_left.mp l.pq h mem
  have zero : r.1 ≠ 0 := fun h => out (by rw [h]; simp [P,Triple.pair])
  have one : r.1 ≠ 1 := fun h => out (by rw [h]; simp [P,Triple.pair])
  obtain ⟨k,ne⟩ := split_digit order shape zero one
  have d := even_difference flat k 0
  rw [e,read_all r l.first,read_all r l.first] at d
  exact ne d

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Parity
end
