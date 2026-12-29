module

public import Order25PrintedProfileOrbitData

/-! Specify the representatives of the profile orbits. -/

public section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.Roster

open ProfileData (sameProfile)

/-- Normalized words in the actual orbit of the indexed manuscript representative. -/
abbrev OrbitWord (i : Fin 10) := {w : Words // sameProfile (printedProfile i) (decodeWord w)}

/-- The ten labelled orbit sizes and their disjoint, exhaustive partition. -/
@[expose] def printedProfileOrbitClaim : Prop :=
  (∀ i : Fin 10, Nat.card (OrbitWord i) =
    (![6, 150, 300, 1200, 1200, 600, 1200, 2400, 600, 120] : Fin 10 → ℕ) i) ∧
  (∀ w : Words, ∃! i : Fin 10, sameProfile (printedProfile i) (decodeWord w)) ∧
  Nat.card Words = 7776

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.Roster
end
