module

public import Cyc22ReverseMirrorLabels
public import Cyc22ReversePaleyOrder

/-! A directed row has one parity and two scalar labels, not an unordered hole pair. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Paley

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Mirror
open TwoDouble TwoDouble.Seed
open scoped Classical

attribute [local instance] primeFact

/-- Orientation, translation and dilation data for the Paley construction. -/
abbrev Directed := Fin 2 × F × F

/-- All Paley addresses with nonzero dilation. -/
@[expose] def directed : Finset Directed :=
  Finset.univ.product (Finset.univ.product (Finset.univ.erase 0))

theorem in_directed (p : Directed) : p ∈ directed ↔ p.2.2 ≠ 0 := by
  simp [directed]

theorem directed_card : directed.card = 2*11*10 := by
  simp [directed,Finset.card_product,ZMod.card]

/-- Complement of the unit tips and the short Paley layer. -/
abbrev largeRow : Keys := (tips ∪ short)ᶜ

theorem directed_layout : Layout largeRow short := by
  have ht : (tips ∪ short).card = 6 := by decide
  have hs : Disjoint tips short := by decide
  constructor
  · rw [largeRow,Finset.card_compl,ZMod.card,ht]
  · decide
  · apply Finset.disjoint_left.mpr
    intro x hx hy
    exact Finset.mem_compl.mp hx (Finset.mem_union.mpr (Or.inr hy))
  intro x
  have hj : x ∈ tips → x ∉ short := fun h => Finset.disjoint_left.mp hs h
  have he : x ∈ tips ↔ x = 1 ∨ x = -1 := by
    simp only [tips,SixField.normD,Finset.mem_insert,Finset.mem_singleton]
  simp only [largeRow,Finset.mem_union,Finset.mem_compl,ne_eq]
  tauto

/-- Translated and dilated Paley layers in the order set by the tag. -/
@[expose] def lead (p : Directed) : Shore :=
  taggedShore p.1 (copy p.2.1 p.2.2 largeRow) (copy p.2.1 p.2.2 short)

theorem lead_keys {p : Directed} (hp : p ∈ directed) :
    pulled p.2.1 p.2.2 (keys (lead p) p.1) = largeRow ∧
    pulled p.2.1 p.2.2 (keys (lead p) (otherBit p.1)) = short := by
  have hd := (in_directed p).mp hp
  have hj := tag_read (colour_ne p.1) (copy p.2.1 p.2.2 largeRow) (copy p.2.1 p.2.2 short)
  simp only [lead,hj.1,hj.2,pull_copy_id _ hd,and_self]

theorem lead_layout {p : Directed} (hp : p ∈ directed) :
    Layout (pulled p.2.1 p.2.2 (keys (lead p) p.1))
      (pulled p.2.1 p.2.2 (keys (lead p) (otherBit p.1))) := by
  rw [(lead_keys hp).1,(lead_keys hp).2]
  exact directed_layout

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Paley
