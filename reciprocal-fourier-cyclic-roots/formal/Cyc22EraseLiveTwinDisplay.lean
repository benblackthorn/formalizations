module

public import Cyc22EraseLiveTwinStops
public import Cyc22EraseFiveMasks

public import Cyc22EraseLiveTernDisplay

public section

open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Tern
  renaming qt → orderedSuit

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Twin
open scoped BigOperators Classical
open Split (layer)
open Tern (equal_layers stay exchange turn flip pull_compl)
open Deck (Suit Fields)

/-- Twin table slot attached to each of the five configurations. -/
@[expose] def pairSlot (n : Five.Index) : Slot :=
  match n.val with
  | 2 => (1,0)
  | 3 => (2,0)
  | 4 => (9,0)
  | _ => (0,0)

/-- First suit built from the four P coordinates of a five-case index. -/
abbrev sheetI (n : Five.Index) := orderedSuit (Five.P n)
/-- Second suit built from the four Q coordinates of a five-case index. -/
abbrev sheetH (n : Five.Index) := orderedSuit (Five.Q n)
/-- Embedding of the five configurations into the fixed-family index. -/
abbrev fiveIndex (n : Five.Index) : Fixed.Index := Sum.inr (Sum.inr (Sum.inr n))

export Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Tern (keyLayer)

theorem data : ∀ n : Five.Index, let a := table (pairSlot n);
    layer (Five.V n) true = a.p.keys ∪ a.m.keys ∧
    layer (Five.V n)ᶜ false = a.r.keys ∪ a.m.keys ∧
    layer (Five.A n) true = (sheetI n).keys ∧
    layer (Five.A n)ᶜ false = (sheetH n).keys := by
  change ∀ n : Five.Index, let a := table (pairSlot n);
      keyLayer (Five.V n) true = a.p.keys ∪ a.m.keys ∧
      keyLayer (Five.V n)ᶜ false = a.r.keys ∪ a.m.keys ∧
      keyLayer (Five.A n) true = (sheetI n).keys ∧
      keyLayer (Five.A n)ᶜ false = (sheetH n).keys
  decide +kernel

theorem ingested {X Y : Finset G} (n : Five.Index)
    (sh : Shape X (table (pairSlot n))) (slots : Fields Y (sheetI n) (sheetH n)) :
    Fixed.Visit X Y := by
  obtain ⟨l,r,i,j⟩ := data n
  have rows : X = Five.V n := equal_layers ((regions sh).1.trans l.symm)
    ((regions sh).2.trans r.symm)
  have cols : Y = Five.A n := equal_layers (slots.1.trans i.symm) (slots.2.trans j.symm)
  exact Or.inl (Fixed.from_pull (fiveIndex n) (1,0) (1,0)
    ((stay X).trans rows) ((stay Y).trans cols))

/-- First suit of a stop before applying its turn. -/
@[expose] def initialI (s : Stop) := if s.turn then s.h else s.i
/-- Second suit of a stop before applying its turn. -/
@[expose] def initialH (s : Stop) := if s.turn then s.i else s.h

theorem stop_at {q : ℂ} {X Y : Finset G} (hq : IsPrimitiveRoot q 22) (live : Live q X Y)
    (j : Fin 13) (sh : Shape X (table (stop j).t))
    (slots : Fields Y (initialI (stop j)) (initialH (stop j))) : False := by
  let s := stop j
  change Shape X (table s.t) at sh
  change Fields Y (initialI s) (initialH s) at slots
  by_cases reversed : s.turn = true
  · obtain ⟨hit,_⟩ := exchange hq live
    apply stationary hq hit j
    · change Shape (turn X) s.row
      simp only [Stop.row,ite_eq_left reversed]
      obtain ⟨p,r,m⟩ := Tern.opposite X
      exact ⟨p.trans sh.minus,r.trans sh.plus,m.trans sh.mid⟩
    · change Fields (turn Y) s.i s.h
      rw [initialI,initialH,ite_eq_left reversed,ite_eq_left reversed] at slots
      constructor
      · have eq : layer (turn Y) true = layer Yᶜ false :=
          Finset.ext (LiveTwo.layer_pull flip Yᶜ true)
        exact eq.trans slots.2
      · have eq : layer (turn Y)ᶜ false = layer Y true := by
          rw [turn,pull_compl,compl_compl]
          exact Finset.ext (LiveTwo.layer_pull flip Y false)
        exact eq.trans slots.1
  apply stationary hq live j
  · change Shape X s.row
    simp only [Stop.row,ite_eq_right reversed]
    exact sh
  · rw [initialI,initialH,ite_eq_right reversed,ite_eq_right reversed] at slots
    exact slots

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Twin
end
