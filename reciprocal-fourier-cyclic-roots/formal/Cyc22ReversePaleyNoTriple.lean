module

public import Cyc22ReversePaleyEight

/-! No three distinct sites can share a word on three distinct shifts. -/

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
  renaming reverse_three → three_points

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Paley

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Mirror

attribute [local instance] primeFact

variable {E D : Keys} {a b x y z : F}

theorem equal_slots (hd : D.card = 3) (hx : x ∉ D) :
    ∃ a ∈ D, ∃ b ∈ D, a ≠ b ∧ word x a = word x b := by
  obtain ⟨i,j,l,hij,hil,hjl,rfl⟩ := three_points hd
  have hi : i ∈ ({i,j,l} : Keys) := by simp
  have hj : j ∈ ({i,j,l} : Keys) := by simp
  have hl : l ∈ ({i,j,l} : Keys) := by simp
  have h1 := word_unit (show x ≠ i from fun h => hx (by rw [h]; exact hi))
  have h2 := word_unit (show x ≠ j from fun h => hx (by rw [h]; exact hj))
  have h3 := word_unit (show x ≠ l from fun h => hx (by rw [h]; exact hl))
  by_cases h : word x i = word x j
  · exact ⟨i,hi,j,hj,hij,h⟩
  by_cases g : word x i = word x l
  · exact ⟨i,hi,l,hl,hil,g⟩
  exact ⟨j,hj,l,hl,hjl,by omega⟩

theorem twin_bound (hd : D.card = 3) (hx : x ∉ D)
    (ht : ∀ e ∈ E, Twins D x e) : E.card ≤ 2 := by
  obtain ⟨a,ha,b,hb,hab,h⟩ := equal_slots hd hx
  have hu := word_unit (show x ≠ a from fun j => hx (j.symm ▸ ha))
  have hs : E ⊆ box a b (word x a) (word x a) :=
    fun e he => box_mem.mpr ⟨(ht e he a ha).symm,((ht e he b hb).symm.trans h.symm)⟩
  have hj := Finset.card_le_card hs
  rw [box_eq_card hab hu] at hj
  exact hj

theorem no_triple (hd : D.card = 3) (he : E.card = 3)
    (ht : ∀ x ∈ E, ∀ y ∈ E, Twins D x y) : False := by
  obtain ⟨x,y,z,hxy,_,_,hr⟩ := three_points he
  have hx : x ∈ E := by simp [hr]
  have hy : y ∈ E := by simp [hr]
  have h := twin_bound hd ((ht x hx y hy).out hxy) (ht x hx)
  omega

theorem Flat.same (h : Flat E D) (ha : a ∈ D) (hx : x ∈ E) (hy : y ∈ E) (hz : z ∈ E)
    (hne : word y a ≠ word x a) (he : word z a = word x a) : Twins D x z := by
  intro b hb
  have hp := h x hx y hy z hz a ha b hb
  unfold area gap at hp
  rw [he,sub_self,zero_mul,sub_zero] at hp
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr hne))).symm

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Paley
