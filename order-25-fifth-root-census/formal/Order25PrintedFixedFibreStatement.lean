module

public import Order25PrintedPhaseStatement
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.Module.Submodule.Range
public import Order25LinesStatement
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Logic.Equiv.Prod

/-! State the relation between fixed counts and the size of an ordinary profile fibre. -/

public section
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.ProfileData

open scoped BigOperators Classical
attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

/-- Each permutation of the profile fixes the two labels zero and one. -/
abbrev fixedNormalized (π : Directions) := ∀ k, π k 0 = 0 ∧ π k 1 = 1

/-- Move the original key and input together, in the printed pullback direction. -/
@[expose] def fixedSlotPerm (g : Actor) : Equiv.Perm (F × F) :=
  Equiv.prodCongr
    ((Equiv.mulLeft₀ g.2.1.val g.2.1.property).trans (Equiv.addRight g.2.2)) g.1

/-- The linear difference between pullback by the site permutation and the identity. -/
@[expose] def fixedDifference (g : Actor) : PhysicalPhaseBoard →ₗ[F] PhysicalPhaseBoard :=
  LinearMap.funLeft F F (fixedSlotPerm g) - LinearMap.id

/-- The original phase space modulo the four families of gauge terms. -/
abbrev FixedPhaseQuotient (π : Directions) := PhysicalPhaseBoard ⧸ physicalFourStrips π

/-- Images under the four-strip quotient of the points whose original move
differs by a strip. Only stable actors are used in the printed claim. -/
@[expose] def fixedPages (π : Directions) (g : Actor) :
    Submodule F (FixedPhaseQuotient π) :=
  ((physicalFourStrips π).comap (fixedDifference g)).map (physicalFourStrips π).mkQ

/-- The image of the pullback differences in the quotient by phase changes. -/
@[expose] def fixedMovementImage (π : Directions) (g : Actor) :
    Submodule F (FixedPhaseQuotient π) :=
  (LinearMap.range (fixedDifference g)).map (physicalFourStrips π).mkQ

/-- Subtract the rank of the combined gauge and permutation differences from 25. -/
@[expose] def fixedRawExponent (π : Directions) (g : Actor) : ℕ :=
  25 - Module.finrank F ↥(physicalFourStrips π ⊔ LinearMap.range (fixedDifference g))

/-- The equivalence classes of positions in the cycles of p. -/
abbrev FixedCycleTag (p : Equiv.Perm (F × F)) :=
  Quotient (Equiv.Perm.SameCycle.setoid p)

/-- Sum the phase values separately on each cycle of the position permutation. -/
@[expose] def fixedCycleScalars (p : Equiv.Perm (F × F)) (X : PhysicalPhaseBoard) :
    FixedCycleTag p → F := fun c =>
  ∑ i : F × F, if Quotient.mk (Equiv.Perm.SameCycle.setoid p) i = c then X i else 0

/-- Rank is taken after summing the original strip generators around the
original permutation cycles. Every fixed slot contributes its singleton. -/
@[expose] def fixedCycleStrips (p : Equiv.Perm (F × F)) (π : Directions) :
    Submodule F (FixedCycleTag p → F) :=
  Submodule.span F {z | ∃ X ∈ physicalFourStrips π, fixedCycleScalars p X = z}

/-- The number of cycles minus the rank of the cycle sums of the gauge terms. -/
@[expose] def fixedCycleExponent (π : Directions) (g : Actor) : ℕ :=
  Nat.card (FixedCycleTag (fixedSlotPerm g)) -
    Module.finrank F (fixedCycleStrips (fixedSlotPerm g) π)

/-- Row and fibre substitutions that preserve the profile up to affine changes of output. -/
abbrev OriginalStableActors (π : Directions) := {g : Actor // stabilizes π g}
/-- Phase tables at the specified profile modulo ordinary equivalence of the resulting matrices. -/
abbrev OriginalOrdinaryFibre (π : Directions) := Quot (fun D E : Offsets =>
  ordinary (panel π D) (panel π E))

/-- The two expressions for b(P), and the exact orbit average on that same
profile's stabilizer. No global actor denominator or transpose quotient. -/
@[expose] def printedFixedFibreClaim : Prop :=
  ∀ π : Directions, fixedNormalized π →
    (∀ g : Actor, stabilizes π g →
      Module.finrank F (fixedPages π g) = fixedRawExponent π g ∧
      Module.finrank F (FixedPhaseQuotient π ⧸ fixedMovementImage π g) =
        fixedRawExponent π g ∧
      fixedRawExponent π g = fixedCycleExponent π g ∧
      Nat.card ↥(fixedPages π g) = 5 ^ fixedCycleExponent π g) ∧
    ((∑ a : OriginalStableActors π, (5 : ℕ) ^ fixedRawExponent π a.val) =
      Nat.card (OriginalStableActors π) * Nat.card (OriginalOrdinaryFibre π) ∧
      (∑ a : OriginalStableActors π, (5 : ℕ) ^ fixedRawExponent π a.val) /
        Nat.card (OriginalStableActors π) = Nat.card (OriginalOrdinaryFibre π))

end LegendrePairs.Order25.FifthCensus.ProfileData
end
