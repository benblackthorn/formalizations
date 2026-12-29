module

public import Order25FifthProfileStatement
public import Mathlib.Data.Fin.VecNotation

/-! Decode the words representing labelled direction profiles. -/

public section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity

open ProfileData (F Directions)

/-- The six permutations fixing zero and one, in lexicographic order. -/
@[expose] def lexPerm : Fin 6 → Equiv.Perm F :=
  ![Equiv.refl F, Equiv.swap 3 4, Equiv.swap 2 3,
    (Equiv.swap 2 3).trans (Equiv.swap 2 4),
    (Equiv.swap 2 4).trans (Equiv.swap 2 3), Equiv.swap 2 4]

/-- The original ten normalized profile words in manuscript order. -/
@[expose] def printedWord : Fin 10 → Fin 5 → Fin 6 :=
  ![![0,0,0,0,0], ![0,0,0,0,1], ![0,0,0,1,1], ![0,0,0,1,2],
    ![0,0,1,1,2], ![0,0,1,2,1], ![0,0,1,2,3], ![0,0,1,2,4],
    ![0,1,2,3,4], ![0,1,2,5,4]]

/-- The literal physical directions selected by that word at the original key k. -/
@[expose] def printedProfile (n : Fin 10) : Directions := fun k =>
  lexPerm (printedWord n ⟨k.val, ZMod.val_lt k⟩)

namespace Roster

/-- A profile word assigns one of six permutation labels to each of the five fibres. -/
abbrev Words := F → Fin 6

/-- Replace each label with the corresponding normalized permutation in lexicographic order. -/
@[expose] def decodeWord (w : Words) : Directions := fun k => lexPerm (w k)

end Roster
end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity
end
