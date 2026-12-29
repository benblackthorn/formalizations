module

public import Cyc22EraseLiveTwinLow

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Twin
open scoped BigOperators Classical
open Split (layer)
open Tern (Three OnRow central)

/-- Two key pairs and a middle triple encoding a twin row. -/
structure Row where
  /-- Ordered paired keys of a twin row. -/
  p : Two
  /-- Ordered absent keys of a twin row. -/
  r : Two
  /-- Ordered middle triple of a twin row. -/
  m : Three

/-- Distinctness and separation conditions on the three groups of row keys. -/
abbrev Row.Proper (a : Row) : Prop :=
  a.p.a ≠ a.p.b ∧ a.r.a ≠ a.r.b ∧ a.m.Proper ∧
    (∀ x ∈ a.p.keys, x ∉ a.r.keys) ∧
    (∀ x ∈ a.p.keys, x ∉ a.m.keys) ∧ (∀ x ∈ a.r.keys, x ∉ a.m.keys)

/-- Agreement of the paired, absent and unpaired sets with a twin row. -/
structure Shape (X : Finset G) (a : Row) : Prop where
  plus : Split.paired X = a.p.keys
  minus : Split.paired Xᶜ = a.r.keys
  mid : Tern.small X true = a.m.keys

variable {q : ℂ} {X Y : Finset G} {a : Row}

theorem regions_raw (X : Finset G) :
    layer X true = Split.paired X ∪ Tern.small X true ∧
    layer Xᶜ false = Split.paired Xᶜ ∪ Tern.small X true := by
  constructor
  · ext x
    simp only [Split.paired,Split.vacant,Tern.small,Finset.mem_union,Finset.mem_sdiff,
        Finset.mem_inter]
    by_cases y : x ∈ layer X false <;> simp [y]
  · ext x
    simp only [Split.paired,Split.vacant,Tern.small,Finset.mem_union,Finset.mem_sdiff,
        Finset.mem_inter,
      bit_compl,Finset.mem_compl]
    by_cases y : x ∈ layer X true <;> simp [y]

theorem regions (sh : Shape X a) :
    layer X true = a.p.keys ∪ a.m.keys ∧ layer Xᶜ false = a.r.keys ∪ a.m.keys := by
  rw [← sh.plus,← sh.minus,← sh.mid]
  exact regions_raw X

theorem row_sizes (sh : Shape X a) (ok : a.Proper) :
    (Split.paired X).card = 2 ∧ (layer X true).card = 5 := by
  have k : a.p.keys.card = 2 := by
    have sep : a.p.a ∉ ({a.p.b} : Finset Key) := by simpa using ok.1
    rw [Two.keys,Finset.card_insert_of_notMem sep,Finset.card_singleton]
  have m : a.m.keys.card = 3 := by
    have sep : a.m.b ∉ ({a.m.c} : Finset Key) := by simpa using ok.2.2.1.2
    rw [Three.keys,Finset.card_insert_of_notMem ok.2.2.1.1,Finset.card_insert_of_notMem sep,
      Finset.card_singleton]
  have dis : Disjoint a.p.keys a.m.keys := Finset.disjoint_left.mpr (fun x => ok.2.2.2.2.1 x)
  have c : (∑ _ ∈ a.p.keys ∪ a.m.keys, (1 : ℕ)) =
      (∑ _ ∈ a.p.keys, (1 : ℕ)) + (∑ _ ∈ a.m.keys, (1 : ℕ)) := by
    rw [Finset.sum_union dis]
  rw [sh.plus,(regions sh).1]
  simp [k,m] at c
  exact ⟨k,c⟩

theorem masked {s t : Key → Key} (sh : Shape X a) (hit : OnRow X s t)
    {x : Key} (hx : x ∈ a.m.keys) : s x = t x := by
  erw [← sh.mid,Tern.central] at hx
  apply sub_eq_zero.mp
  apply hit.minus x
  erw [bit_compl,Finset.mem_compl]
  exact not_not.mpr hx.1

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Twin
end
