module

public import Cyc22EraseLiveTwinBasis

public section

open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Frame
  renaming K → Rim

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Twin
open scoped BigOperators Classical
open Deck (Suit)

/-- Ordered suit attached to each of the eleven rim shapes. -/
@[expose] def order : Rim → Suit
  | 0 => ⟨2,9,4,7⟩
  | 1 => ⟨5,6,9,7⟩
  | 2 => ⟨9,2,6,8⟩
  | 3 => ⟨4,7,5,6⟩
  | 4 => ⟨0,7,5,6⟩
  | 5 => ⟨0,4,5,6⟩
  | 6 => ⟨0,6,4,7⟩
  | 7 => ⟨0,5,4,7⟩
  | 8 => ⟨0,7,3,9⟩
  | 9 => ⟨3,5,7,10⟩
  | _ => ⟨9,10,4,5⟩

/-- Normalized middle triple attached to a rim shape. -/
@[expose] def core (i : Rim) := basis (decide (i.val < 3))

/-- A rim index and one of three pair decompositions. -/
abbrev Slot := Rim × Fin 3

/-- Row obtained by splitting the selected rim suit into two pairs. -/
@[expose] def table (t : Slot) : Row :=
  let U := order t.1
  let M := core t.1
  match t.2.val with
  | 0 => ⟨⟨U.a,U.b⟩,⟨U.c,U.d⟩,M⟩
  | 1 => ⟨⟨U.a,U.c⟩,⟨U.b,U.d⟩,M⟩
  | _ => ⟨⟨U.a,U.d⟩,⟨U.b,U.c⟩,M⟩

theorem proper : ∀ t : Slot, (table t).Proper := by decide

theorem constant_only : ∀ t : Slot, Flat (table t) ↔ t.1 = 0 := by decide

theorem centers : ∀ ap : Bool, keySum (basis ap).keys = 0 := by decide

/-- Classification by the rim list up to negation under the moment constraint. -/
abbrev Listed (ap : Bool) (U : Finset Key) : Prop :=
  2*squares (basis ap).keys + squares U + (keySum U)^2 = 0 →
    ∃ i : Rim, ((basis ap).keys = (core i).keys ∧ U = (order i).keys) ∨
      ((basis ap).keys = Tern.mirror (core i).keys ∧ U = Tern.mirror (order i).keys)

theorem listed : ∀ ap : Bool, ∀ U ∈ ((basis ap).keysᶜ).powersetCard 4, Listed ap U := by
  have scan : ∀ ap : Bool, ∀ U : ↥(((basis ap).keysᶜ).powersetCard 4),
      Listed ap U.val := by decide +kernel
  exact fun ap U h => scan ap ⟨U,h⟩

/-- Realization of two key sets by a rim split in either order. -/
abbrev Decode (i : Rim) (U V : Finset Key) : Prop :=
  ∃ n : Fin 3, (U = (table (i,n)).p.keys ∧ V = (table (i,n)).r.keys) ∨
    (V = (table (i,n)).p.keys ∧ U = (table (i,n)).r.keys)

theorem decode : ∀ i : Rim, ∀ U ∈ (order i).keys.powersetCard 2,
    Decode i U ((order i).keys \ U) := by
  have scan : ∀ i : Rim, ∀ U : ↥((order i).keys.powersetCard 2),
      Decode i U.val ((order i).keys \ U.val) := by decide +kernel
  exact fun i U h => scan i ⟨U,h⟩

theorem middle : ∀ t : Slot, (table t).m.keys = (core t.1).keys := by decide

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Twin
end
