module

public import Order25LinesRestore
public import Order25OverlapClasses
public import Order25OrbitOrdinaryPositive
public import Mathlib.SetTheory.Cardinal.Finite

/-! Count ordinary complex classes with translations on both axes using the exponent
classification. -/

public section

namespace LegendrePairs.Order25.Lines.Orbit.Compare

open LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale
open scoped Classical ComplexConjugate

open Order25.RowIncidence.Physical (Both both_tag)

/-- Ordinary classes with nonzero translations of both the rows and the columns. -/
abbrev TwoArm := {c : Classes // Both c}

theorem on_both (c : Classes) : Both c ↔ Affine.Positive.OnBoth (restore c) := by
  constructor
  · rintro ⟨H,rfl,h⟩
    exact ⟨digits H,rfl,positive_digits H,row_digits H,(col_digits H).mpr h⟩
  · rintro ⟨A,e,h,t,u⟩
    exact ⟨asDeck A h t,restore_injective ((asDeck_tag A h t).trans e),asDeck_col A h t u⟩

/-- Map a class with both translations to its ordinary exponent class. -/
noncomputable def twoIndex (x : TwoArm) : Affine.Positive.BothPositions :=
  ⟨restore x.val,(on_both x.val).mp x.property⟩

theorem two_index_bijective : Function.Bijective twoIndex := by
  constructor
  · intro x y e
    exact Subtype.ext (restore_injective (congrArg Subtype.val e))
  · rintro ⟨q,A,e,h,t,u⟩
    have hc : Both (tag (asDeck A h t)) := (both_tag _).mpr (asDeck_col A h t u)
    exact ⟨⟨tag (asDeck A h t),hc⟩,Subtype.ext ((asDeck_tag A h t).trans e)⟩

/-- Identify the two-sided translation classes with their exponent-class indices. -/
noncomputable def twoEquiv : TwoArm ≃ Affine.Positive.BothPositions :=
  Equiv.ofBijective twoIndex two_index_bijective

/-- Pass from two-sided complex classes to exponent classes with both translations. -/
noncomputable def bothClasses : TwoArm ≃ Affine.BothClasses Affine.Positive.fifth :=
  twoEquiv.trans Affine.Positive.bothIdentify

theorem two_read (x : TwoArm) : (twoEquiv x).val = restore x.val := by rfl

theorem classes_read (x : TwoArm) : (bothClasses x).val = restore x.val := by rfl

theorem both_card : Nat.card {c : Classes // Both c} = 5536 := by
  let : Fintype Affine.Positive.BothPositions := Affine.Positive.bothPositionsTable
  exact (Nat.card_congr twoEquiv).trans
    (Nat.card_eq_fintype_card.trans Affine.Positive.original_both)

end LegendrePairs.Order25.Lines.Orbit.Compare
