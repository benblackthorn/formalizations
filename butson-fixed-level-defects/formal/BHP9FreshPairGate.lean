module

public import BHP9FreshGenerated

public section

/- Equivalent local tests on the action images, without assuming inverse labels
   are equal as elements of the abstract generated group. -/
namespace BHP9.Fresh.Scan.Gate
open Butson.TensorScale.Literal
open scoped Matrix

/-- Image of a lifted twist generator in the physical action. -/
@[expose] noncomputable def image (u : Unit12) : Mat :=
  action H primitive powers balanced (liftLetter H primitive powers balanced u)

/-- Entries are the prescribed twisted rectangle phases divided by six. -/
@[expose] def Ordered (X : Mat) (u : Unit12) : Prop :=
  ∀ p q : Cell, (6 : ℂ) * X p q = tone ((u : ZMod 12) * Orbit.code p q)

theorem ordered_iff (X : Mat) (u : Unit12) : Ordered X u ↔ X = basic u := by
  constructor
  · intro h
    apply Matrix.ext
    intro p q
    apply mul_left_cancel₀ (show (6 : ℂ) ≠ 0 by norm_num)
    exact (h p q).trans (code_letter u p q)
  · rintro rfl p q
    exact (code_letter u p q).symm

end BHP9.Fresh.Scan.Gate
