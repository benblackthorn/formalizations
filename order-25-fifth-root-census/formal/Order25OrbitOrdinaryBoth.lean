module

public import Order25OrbitAffineUnion
import Order25OrbitOrdinaryIncidence

public section

/- Exactly Intersection w on the existing ordinary quotient of tables.
   The equivalence bothChart transports classes, not a list of entries. -/
namespace LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale.Affine.Plain

variable {K : Type*} [CommRing K] (w : Fifth K) [IsDomain K] [CharZero K]

/-- Enumerate classes with both translations by the affine orbits of the coefficient grids. -/
@[instance_reducible] noncomputable def bothTable : Fintype (BothClasses w) := by
  letI : Fintype Classes := classTable
  exact Fintype.ofEquiv Classes (bothChart w).symm

theorem both_count : @Fintype.card (BothClasses w) (bothTable w) = 5536 := by
  let : Fintype Classes := classTable
  let : Fintype (BothClasses w) := bothTable w
  exact (Fintype.card_congr (bothChart w)).trans grid_card

end LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale.Affine.Plain
