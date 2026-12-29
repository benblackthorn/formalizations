module

public import Cyc22EraseLiveTernStop
public import Cyc22EraseWideMasks

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Tern
open scoped BigOperators Classical
open Split (layer in_layer tag)
open Deck (Suit Fields)

/-- Conversion of a residue triple to the three-key structure. -/
@[expose] def tr (p : Wide.Triad) : Three := ⟨p.1,p.2.1,p.2.2⟩

/-- Conversion of a residue quadruple to a suit. -/
@[expose] def qt (u : Wide.Quad) : Suit := ⟨u.1,u.2.1,u.2.2.1,u.2.2.2⟩

/-- Chart formed from the four support lists of a wide configuration. -/
@[expose] def showAt (n : Wide.Index) : Chart :=
  ⟨tr (Wide.P n),tr (Wide.Q n),qt (Wide.I n),qt (Wide.J n)⟩

/-- Agreement of the row and field layers with the given chart. -/
abbrev AtChart (X Y : Finset G) (s : Chart) := Rows X s.p s.r ∧ Fields Y s.i s.h

/-- Equality of the four port and suit key sets with a chart. -/
abbrev Fits (t : Ticket) (I H : Suit) (s : Chart) : Prop :=
  (portP t).keys = s.p.keys ∧ (portR t).keys = s.r.keys ∧
    ∃ d : Key, d ≠ 0 ∧ I.keys = (s.i.scale d).keys ∧ H.keys = (s.h.scale d).keys

/-- Representation by a wide chart or one of the nine tabulated stops. -/
abbrev Covered (t : Ticket) (I H : Suit) : Prop :=
  (∃ n : Wide.Index, Fits t I H (showAt n)) ∨ ∃ j : Fin 9, Fits t I H (stop j)

/-- Embedding of a wide configuration into the full fixed-family index. -/
abbrev wideIndex (n : Wide.Index) : Fixed.Index := Sum.inr (Sum.inr (Sum.inl n))

/-- The keys in the layer of X selected by the Boolean b. -/
@[expose] def keyLayer (X : Finset G) (b : Bool) : Finset Key := layer X b

theorem printed : ∀ n : Wide.Index,
    layer (Wide.A n) true = beside (showAt n).p.keys ∧
    layer (Wide.A n)ᶜ false = beside (showAt n).r.keys ∧
    layer (Wide.V n) true = (showAt n).i.keys ∧
    layer (Wide.V n)ᶜ false = (showAt n).h.keys := by
  change ∀ n : Wide.Index,
      keyLayer (Wide.A n) true = beside (showAt n).p.keys ∧
      keyLayer (Wide.A n)ᶜ false = beside (showAt n).r.keys ∧
      keyLayer (Wide.V n) true = (showAt n).i.keys ∧
      keyLayer (Wide.V n)ᶜ false = (showAt n).h.keys
  decide +kernel

theorem equal_layers {X Y : Finset G}
    (m : layer X true = layer Y true) (n : layer Xᶜ false = layer Yᶜ false) : X = Y := by
  rw [bit_compl,bit_compl] at n
  have e : layer X false = layer Y false := by
    simpa only [compl_compl] using congrArg (fun s : Finset Split.Key => sᶜ) n
  ext i
  obtain ⟨⟨b,x⟩,rfl⟩ := Split.address.surjective i
  change tag b x ∈ X ↔ tag b x ∈ Y
  rw [← in_layer,← in_layer]
  cases b
  · rw [e]
  · rw [m]

theorem accepted {X Y : Finset G} {n : Wide.Index} (hit : AtChart X Y (showAt n)) :
    Fixed.Visit X Y := by
  obtain ⟨a,b,c,d⟩ := printed n
  have rows : X = Wide.A n := equal_layers (hit.1.left.trans a.symm) (hit.1.right.trans b.symm)
  have cols : Y = Wide.V n := equal_layers (hit.2.1.trans c.symm) (hit.2.2.trans d.symm)
  exact Or.inl (Fixed.from_pull (wideIndex n) (1,0) (1,0)
    ((stay X).trans rows) ((stay Y).trans cols))

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Tern
end
