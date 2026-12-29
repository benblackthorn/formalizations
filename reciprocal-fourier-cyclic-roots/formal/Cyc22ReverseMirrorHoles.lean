module

public import Cyc22ReverseMirrorStencil

/-! Physical row holes and short column labels determine the remaining two sets. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Mirror

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

theorem pull_compl (a b : F) (H : Keys) :
    pulled a b Hᶜ = (pulled a b H)ᶜ := by
  ext x
  simp [pulled]

theorem pull_union (a b : F) (X Y : Keys) :
    pulled a b (X ∪ Y) = pulled a b X ∪ pulled a b Y := by
  ext x
  simp [pulled]

theorem pull_size {a b : F} (hb : b ≠ 0) {H : Keys} (h : pulled a b H = tips) :
    H.card = 2 := by
  rw [← pulled_card a H hb,h]; decide

theorem holes {a b : F} {M N : Keys} (z : Layout (pulled a b M) (pulled a b N)) :
    pulled a b (M ∪ N)ᶜ = tips := by
  rw [pull_compl,pull_union]
  ext x
  rw [Finset.mem_compl,z.cover]
  simp only [tips,SixField.normD,Finset.mem_insert,Finset.mem_singleton,ne_eq]
  tauto

theorem bigger {M N : Keys} (z : Layout M N) : M = (tips ∪ N)ᶜ := by
  ext x
  rw [Finset.mem_compl,Finset.mem_union]
  have h : x ∈ M ∨ x ∈ N ↔ x ∉ tips := by
    rw [← Finset.mem_union,z.cover]
    simp [tips,SixField.normD]
  have hd : x ∈ M → x ∉ N := fun hx => Finset.disjoint_left.mp z.apart hx
  tauto

theorem four_reflect (t : F) (ht : t ∈ rowFour) : -t ∈ rowFour := by
  simp only [rowFour,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> simp [rowFour]

theorem three_reflect (t : F) (ht : t ∈ visible) : -t ∈ visible := by
  simp only [visible,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl <;> simp [visible]

theorem canonical_layout : Layout (tips ∪ rowFour)ᶜ rowFour := by
  have ha : Disjoint tips rowFour := by decide
  have hb : tips.card = 2 := by decide
  have hc : rowFour.card = 4 := by decide
  refine ⟨?_,hc,?_,?_⟩
  · rw [Finset.card_compl,Finset.card_union_of_disjoint ha,hb,hc]
    simp [ZMod.card]
  · exact Finset.disjoint_left.mpr fun _ hx hy =>
      Finset.mem_compl.mp hx (Finset.mem_union_right _ hy)
  intro x
  have hd : x ∈ tips → x ∉ rowFour := fun h => Finset.disjoint_left.mp ha h
  have ht : x ∈ tips ↔ x = 1 ∨ x = -1 := by simp [tips,SixField.normD]
  rw [Finset.mem_union,Finset.mem_compl,Finset.mem_union]
  simp only [ne_eq]
  tauto

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Mirror
