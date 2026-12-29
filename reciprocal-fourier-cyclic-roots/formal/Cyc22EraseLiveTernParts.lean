module

public import Cyc22EraseLiveTernMirror

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Tern
open scoped BigOperators Classical
open Split (paired)

/-- Index of one of four bands and one of ten triple splits. -/
abbrev Ticket := Fin 4 × Fin 10

/-- Ten tabulated decompositions of six keys into two triples. -/
@[expose] def cutAt (a b c d e f : Key) (n : Fin 10) : Three × Three :=
  match n.val with
  | 0 => (⟨a,b,c⟩,⟨d,e,f⟩)
  | 1 => (⟨a,b,d⟩,⟨c,e,f⟩)
  | 2 => (⟨a,b,e⟩,⟨c,d,f⟩)
  | 3 => (⟨a,b,f⟩,⟨c,d,e⟩)
  | 4 => (⟨a,c,d⟩,⟨b,e,f⟩)
  | 5 => (⟨a,c,e⟩,⟨b,d,f⟩)
  | 6 => (⟨a,c,f⟩,⟨b,d,e⟩)
  | 7 => (⟨a,d,e⟩,⟨b,c,f⟩)
  | 8 => (⟨a,d,f⟩,⟨b,c,e⟩)
  | _ => (⟨a,e,f⟩,⟨b,c,d⟩)

/-- Oriented triple decomposition for the selected band and split. -/
@[expose] def cut (t : Ticket) : Three × Three :=
  let n := t.2
  match t.1.val with
  | 0 => let p := cutAt 0 3 4 5 7 9 n; if n=9 then p.swap else p
  | 1 => let p := cutAt 0 2 3 4 6 9 n; if n=0 ∨ n=5 ∨ n=6 then p.swap else p
  | 2 => let p := cutAt 2 3 5 6 7 9 n; if n=2 then p.swap else p
  | _ => let p := cutAt 3 4 6 7 8 9 n; if n=0 ∨ n=5 ∨ n=6 then p.swap else p

/-- First triple of the oriented band decomposition. -/
abbrev portP (t : Ticket) := (cut t).1
/-- Second triple of the oriented band decomposition. -/
abbrev portR (t : Ticket) := (cut t).2

theorem cut_facts : ∀ t : Ticket, (portP t).Proper ∧ (portR t).Proper ∧
    (beside (portP t).keys).card = 5 ∧ (portP t).keys.card = 3 := by decide

/-- Representation by the two triples of a band split in either order. -/
abbrev Decode (i : Fin 4) (U V : Finset Key) : Prop :=
  ∃ n : Fin 10, (U = (portP (i,n)).keys ∧ V = (portR (i,n)).keys) ∨
    (V = (portP (i,n)).keys ∧ U = (portR (i,n)).keys)

theorem decoded {X : Finset G} {i : Fin 4} (a : Facing X i) :
    Decode i (Split.paired X) (Split.paired Xᶜ) := by
  have table : ∀ j : Fin 4, ∀ U : ↥((band j).powersetCard 3),
      Decode j U.val (band j \ U.val) := by decide +kernel
  have e : band i \ Split.paired X = Split.paired Xᶜ := by
    rw [← a.code]
    ext x
    erw [Finset.mem_sdiff,wheel,Finset.mem_union]
    exact ⟨fun h => h.1.resolve_left h.2,
      fun r => ⟨Or.inr r,fun p => Finset.disjoint_left.mp (apart X) p r⟩⟩
  have sub : Split.paired X ⊆ band i := by
    rw [← a.code]
    exact fun _ h => Finset.mem_union.mpr (Or.inl h)
  have u := table i ⟨_,Finset.mem_powersetCard.mpr ⟨sub,a.three⟩⟩
  dsimp only at u
  rwa [e] at u

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Tern
end
