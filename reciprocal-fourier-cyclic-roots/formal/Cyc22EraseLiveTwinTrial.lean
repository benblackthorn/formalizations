module

public import Cyc22EraseLiveTwinMinor

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Twin
open scoped BigOperators Classical
open Split.Dyad (chi chi_add)
open Tern (Four flat Uniform)
open Deck (Suit Fields residue character value)

variable {q : ℂ} {X Y : Finset G} {I H : Suit} {t : Slot}

/-- Frequency and coefficient checks for the residual of a twin row. -/
abbrev Trial (a : Row) (I H : Suit) : Prop :=
  (∀ r : Key, r ≠ 0 → residual (residue r) a I H = 0) ∧ Uniform (signedR a I H)

theorem trial (hq : IsPrimitiveRoot q 22) (live : Live q X Y)
    (sh : Shape X (table t)) (slots : Fields Y I H) (f : I.Proper) :
    Trial (table t) I H := by
  have z := (read_signed (chi_add hq) (table t) I H).trans (singular hq live sh slots f)
  refine ⟨?_,flat hq _ z⟩
  intro r nz
  rw [← read_signed (character r)]
  exact Deck.reduce hq _ z nz

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Twin
end
