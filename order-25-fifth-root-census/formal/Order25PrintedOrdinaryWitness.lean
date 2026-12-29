module

public import Order25PrintedOrdinarySolution
public import Order25PrintedFibreCountCompatibility

/-! Give a zero-offset matrix illustrating the ordinary class calculation. -/

public section
namespace LegendrePairs.Order25.FifthCensus.ProfileData

open LegendrePairs.Order25.Lines.Orbit.Pointed (OrdinaryFibre)
open LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity
  (printedProfile)
open LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.Roster
  (printed_ordinary_count_at)

/-- A literal zero-offset class in the original 00112 fibre and the two
original count entries that the count-preserving mutation exchanges. -/
theorem printedOrdinary_instance :
    (∃ x : OrdinaryFibre (printedProfile 4), x = Quot.mk _ (0 : Offsets)) ∧
    Nat.card (OrdinaryFibre (printedProfile 4)) = 39375 ∧
    Nat.card (OrdinaryFibre (printedProfile 5)) = 20375 :=
  ⟨⟨Quot.mk _ (0 : Offsets),rfl⟩,printedOrdinaryClasses (4 : Fin 10),
    printed_ordinary_count_at (5 : Fin 10)⟩

end LegendrePairs.Order25.FifthCensus.ProfileData
