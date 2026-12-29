module

public import Order25LinesFixedBoth

/-! Count ordinary classes fixed by transposition. -/

public section

namespace LegendrePairs.Order25.Lines.Orbit.Compare

open LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale
open scoped Classical ComplexConjugate

/-- The ordinary row-translation classes preserved by transpose. -/
abbrev FixedDeck := {c : Classes // FixedBoth c}

/-- Recover the exponent-class index of a transpose-stable class. -/
noncomputable def fixedIndex (x : FixedDeck) : Affine.Positive.Positions :=
  ⟨restore x.val,(eligible x.val).mp x.property⟩

theorem fixed_bijective : Function.Bijective fixedIndex := by
  constructor
  · intro x y e
    exact Subtype.ext (restore_injective (congrArg Subtype.val e))
  · intro x
    obtain ⟨c,h⟩ := eligible_preimage x.val x.property
    have hf : FixedBoth c := (eligible c).mpr (by rw [h]; exact x.property)
    exact ⟨⟨c,hf⟩,Subtype.ext h⟩

/-- Transpose-stable ordinary classes biject with the eligible exponent-class indices. -/
noncomputable def fixedEquiv : FixedDeck ≃ Affine.Positive.Positions :=
  Equiv.ofBijective fixedIndex fixed_bijective

theorem fixed_read (x : FixedDeck) : (fixedEquiv x).val = restore x.val := by rfl

/-- Fixed points of transpose among two-sided classes give all transpose-stable row classes. -/
noncomputable def turnFixed : {x : TwoArm // turn x = x} ≃ FixedDeck where
  toFun x := ⟨x.val.val,(fixed_iff x.val).mp x.property⟩
  invFun x :=
    let p : TwoArm := ⟨x.val,fixed_implies_both x.val x.property⟩
    ⟨p,(fixed_iff p).mpr x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem turn_fixed_read (x : {x : TwoArm // turn x = x}) :
    (fixedEquiv (turnFixed x)).val = (bothClasses x.val).val :=
  (fixed_read (turnFixed x)).trans (classes_read x.val).symm

theorem fixed_card : Nat.card {c : Classes // FixedBoth c} = 820 := by
  let : Fintype Affine.Positive.Positions := Affine.Positive.table
  exact (Nat.card_congr fixedEquiv).trans
    (Nat.card_eq_fintype_card.trans Affine.Positive.original_fixed)

theorem turn_card : Nat.card {x : TwoArm // turn x = x} = 820 :=
  (Nat.card_congr turnFixed).trans fixed_card

end LegendrePairs.Order25.Lines.Orbit.Compare
