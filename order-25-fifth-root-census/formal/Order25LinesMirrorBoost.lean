module

public import Order25LinesMirrorLabels
public import Order25LinesSilent
import Mathlib.Algebra.Field.ZMod

/-! For row reflection, count stable profiles satisfying the extra gauge condition for each
fibre multiplier. -/

public section

namespace LegendrePairs.Order25.Lines.Orbit.Tame

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open scoped Classical

open Order25.RowIncidence.Geometry (Line Labels)
open Order25.RowIncidence.Geometry.Reversal (invariant_iff)

/-- Reflection-stable profiles with one direction on nonzero fibres taking −1 to 1/q. -/
abbrev Boosted (q : Nonzero5) :=
  {x : Mirrors q // (spinMirror q).Extra x.val}

theorem first_flip (q : Nonzero5) (x : Mirrors q) : flipLine (x.val 0) = x.val 0 := by
  have h := (mirror_read q x.val).mp x.property 0
  rwa [mul_zero] at h

theorem next_flip (q : Nonzero5) (x : Boosted q) :
    flipLine (x.val.val 1) = x.val.val 1 := by
  have h := (mirror_read q _).mp x.val.property 1
  rwa [mul_one,x.property.1 q.val q.property] at h

theorem minus_image (l : Line) (h : flipLine l=l) : l.val (-1) = -1 := by
  have e := (invariant_iff l).mp h 1
  rwa [l.property.2] at e

theorem boosted_key (q : Nonzero5) (x : Boosted q) : q.val = -1 := by
  have h : q.val * (x.val.val 1).val (-1) = 1 := x.property.2
  rw [minus_image _ (next_flip q x),mul_neg_one] at h
  exact (neg_neg q.val).symm.trans (congrArg Neg.neg h)

/-- Use the first fixed direction at zero and the second at all nonzero fibres. -/
def twoColours (z : FixedBy flipLine × FixedBy flipLine) : Labels :=
  fun k => if k=0 then z.1.val else z.2.val

theorem twoColours_stable (q : Nonzero5) (z : FixedBy flipLine × FixedBy flipLine) :
    Stable (spinMirror q).actor (twoColours z) := by
  apply (mirror_read q _).mpr
  intro k
  by_cases hk : k=0
  · subst k
    simpa only [twoColours,mul_zero,ite_true] using z.1.property
  · have hm := mul_ne_zero q.property hk
    simpa only [twoColours,ite_eq_right hm,ite_eq_right hk] using z.2.property

theorem twoColours_extra (q : Nonzero5) (hn : q.val = -1)
    (z : FixedBy flipLine × FixedBy flipLine) :
    (spinMirror q).Extra (twoColours z) := by
  constructor
  · intro k hk
    simp only [twoColours,ite_eq_right hk,ite_eq_right (one_ne_zero : (1 : F) ≠ 0)]
  · change q.val * z.2.val.val (-1) = 1
    rw [minus_image _ z.2.property,hn]; decide

/-- For fibre negation the extra profiles correspond exactly to two reflection-fixed directions. -/
def colourRead (q : Nonzero5) (hn : q.val = -1) :
    Boosted q ≃ FixedBy flipLine × FixedBy flipLine where
  toFun x := (⟨x.val.val 0,first_flip q x.val⟩,⟨x.val.val 1,next_flip q x⟩)
  invFun z := ⟨⟨twoColours z,twoColours_stable q z⟩,twoColours_extra q hn z⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    funext k
    change (if k=0 then x.val.val 0 else x.val.val 1) = x.val.val k
    by_cases hk : k=0
    · subst k
      exact ite_eq_left rfl
    · exact (ite_eq_right hk).trans (x.property.1 k hk).symm
  right_inv _ := rfl

theorem boosted_size (q : Nonzero5) :
    Nat.card (Boosted q) = if q.val = -1 then 4 else 0 := by
  by_cases hn : q.val = -1
  · rw [ite_eq_left hn,Nat.card_congr (colourRead q hn),size_prod,fixedFlip_card]
  · have e : Boosted q ≃ Empty := {
      toFun := fun x => (hn (boosted_key q x)).elim
      invFun := fun x => x.elim
      left_inv := fun x => (hn (boosted_key q x)).elim
      right_inv := fun x => x.elim }
    rw [ite_eq_right hn,Nat.card_congr e,Nat.card_eq_fintype_card]; decide

end LegendrePairs.Order25.Lines.Orbit.Tame
