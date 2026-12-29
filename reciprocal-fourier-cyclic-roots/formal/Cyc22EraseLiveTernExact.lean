module

public import Cyc22EraseLiveTernJoint
public import Cyc22EraseLiveResidues

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Tern
open scoped BigOperators Classical
open Deck (Roll Suit Fields residue character value)
open Split.Dyad (chi chi_add)

variable {q : ℂ} {X Y : Finset G} {P R : Three} {I H : Suit}

/-- Constancy of a cyclic coefficient array. -/
abbrev Uniform (p : Roll) : Prop := ∀ x, p x = p 0

/-- Vanishing frequency tests together with uniformity of the integer coefficients. -/
abbrev Trial (P R : Three) (I H : Suit) : Prop :=
  (∀ r : Key, r ≠ 0 → result (residue r) P R I H = 0) ∧ Uniform (resultR P R I H)

theorem flat (hq : IsPrimitiveRoot q 22) (p : Roll)
    (hit : value (chi q) p = 0) : Uniform p := by
  intro x
  simpa [Split.Trace.fold] using Split.Trace.same_fold hq p (fun j => j) hit x

theorem trial (hq : IsPrimitiveRoot q 22) (live : Live q X Y)
    (atX : Rows X P R) (slots : Fields Y I H) (f : I.Proper) : Trial P R I H := by
  have z := (read_result (chi_add hq) P R I H).trans (required hq live atX slots f)
  refine ⟨?_,flat hq _ z⟩
  intro r nz
  rw [← read_result (character r)]
  exact Deck.reduce hq _ z nz

theorem pivot_axis (hq : IsPrimitiveRoot q 22)
    (spot : ∃ r : Key, r ≠ 0 ∧ (axis (residue r) P I).a ≠ 0) :
    (axis (chi q) P I).a ≠ 0 := by
  obtain ⟨r,nz,ne⟩ := spot
  intro zero
  apply ne
  rw [← first_axis (character r)]
  exact Deck.reduce hq _ ((first_axis (chi_add hq) P I).trans zero) nz

theorem pivot_focus (hq : IsPrimitiveRoot q 22) {p : Key}
    (spot : ∃ r : Key, r ≠ 0 ∧ focus (residue r) P I p ≠ 0) :
    focus (chi q) P I p ≠ 0 := by
  obtain ⟨r,nz,ne⟩ := spot
  intro zero
  apply ne
  rw [← read_focus (character r)]
  exact Deck.reduce hq _ ((read_focus (chi_add hq) P I p).trans zero) nz

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Tern
end
