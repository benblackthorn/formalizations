module

public import Order25TwiceOrbit

/-! For fibre multipliers of order four, identify the two stable direction assignments that
gain a factor of five and the ten that do not. -/

public section

noncomputable section
namespace Order25.RowIncidence.Geometry.Twice
attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact
open Reversal (choice bit determine)
open scoped Classical

/-- The correction uses the swap of two and three at slope two and identity at slope three. -/
def required (q : F) : Bool := if q=2 then true else false

variable (m : Quarter.Mult)

theorem signed (b : Bool) :
    m.val * (choice b).val 2 = 1 ↔ b = required m.val :=
  (by decide : ∀ q : F, ∀ a : Bool, q=2 ∨ q=3 →
    (q * (choice a).val 2 = 1 ↔ a = required q)) m.val b m.property

theorem correct_fan (x : Bool × Line) :
    Correct m.val (fan m x) ↔ x.2 = choice (required m.val) := by
  constructor
  · rintro ⟨equal,h⟩
    have last : -m.val ≠ 0 :=
      (by decide : ∀ q : F, q=2 ∨ q=3 → -q ≠ 0) m.val m.property
    have e := equal (-m.val) last
    rw [at_last,at_one] at e
    have b := determine x.2 ((paint_iff _).mp e)
    have hb : bit x.2 = required m.val := by
      apply (signed m _).mp
      rw [b]
      rw [at_one] at h
      exact h
    exact b.symm.trans (congrArg choice hb)
  · intro h
    constructor
    · intro k hk
      rcases cases_key m k with e|e|e|e|e
      · exact (hk e).elim
      · rw [e]
      · rw [e,at_m,at_one,h,paint_choice,paint_choice,paint_choice]
      · rw [e,at_four,at_one,h,paint_choice,paint_choice]
      · rw [e,at_last,at_one,h,paint_choice]
    · rw [at_one,h]
      exact (signed m _).mpr rfl

theorem corrected_iff (L : Pattern m.val) :
    Correct m.val L.val ↔ ((layout m).symm L).2 = choice (required m.val) := by
  obtain ⟨x,rfl⟩ := (layout m).surjective L
  rw [Equiv.symm_apply_apply]
  exact correct_fan m x

/-- Stable patterns that gain a factor of five in the count of fixed phase classes. -/
abbrev Gain := {L : Pattern m.val // Correct m.val L.val}
/-- Stable patterns whose count of fixed phase classes needs no correction factor. -/
abbrev Usual := {L : Pattern m.val // ¬Correct m.val L.val}

/-- The bit at the fixed key remains free. The common line on all other
keys is forced to the unique line of eigenvalue q⁻¹. -/
def gains : Bool ≃ Gain m where
  toFun b := ⟨layout m (b,choice (required m.val)),
    (correct_fan m (b,choice (required m.val))).mpr rfl⟩
  invFun x := ((layout m).symm x.val).1
  left_inv b := by
    change ((layout m).symm (layout m (b,choice (required m.val)))).1 = b
    rw [Equiv.symm_apply_apply]
  right_inv x := by
    apply Subtype.ext
    have h := (corrected_iff m x.val).mp x.property
    change layout m (((layout m).symm x.val).1,choice (required m.val)) = x.val
    have he : (((layout m).symm x.val).1,choice (required m.val)) = (layout m).symm x.val :=
      Prod.ext rfl h.symm
    rw [he,Equiv.apply_symm_apply]

theorem two : Fintype.card (Gain m) = 2 :=
  (Fintype.card_congr (gains m)).symm.trans (by decide)

theorem ten : Fintype.card (Usual m) = 10 := by
  have h := Fintype.card_subtype_compl (fun L : Pattern m.val => Correct m.val L.val)
  rw [twelve,two] at h
  exact h

end Order25.RowIncidence.Geometry.Twice
