module

public import Order25FifthProfileStatement
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Logic.Equiv.Basic

/-! State the ordinary class count for each of the ten profiles. -/

public section
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.ProfileData

/-- The ordinary column of the first profile table. Words are read at the
original key k in lexicographic direction order (fixing 0 and 1). Offsets
range over all functions of s,k. Equivalence is ordinary equivalence of
the physical panels, with no additional identification by transpose. -/
@[expose] def printedOrdinaryClaim : Prop :=
  let direction : Fin 6 → Equiv.Perm F :=
    ![Equiv.refl F, Equiv.swap 3 4, Equiv.swap 2 3,
      (Equiv.swap 2 3).trans (Equiv.swap 2 4),
      (Equiv.swap 2 4).trans (Equiv.swap 2 3), Equiv.swap 2 4]
  let word : Fin 10 → Fin 5 → Fin 6 :=
    ![![0,0,0,0,0], ![0,0,0,0,1], ![0,0,0,1,1], ![0,0,0,1,2],
      ![0,0,1,1,2], ![0,0,1,2,1], ![0,0,1,2,3], ![0,0,1,2,4],
      ![0,1,2,3,4], ![0,1,2,5,4]]
  let π : Fin 10 → Directions := fun i k =>
    direction (word i ⟨k.val,ZMod.val_lt k⟩)
  let count : Fin 10 → ℕ :=
    ![5536,25850,12250,39375,39375,20375,39375,78125,19700,4080]
  ∀ i : Fin 10, Nat.card (Quot (fun D E : Offsets =>
    ordinary (panel (π i) D) (panel (π i) E))) = count i

end LegendrePairs.Order25.FifthCensus.ProfileData
end
