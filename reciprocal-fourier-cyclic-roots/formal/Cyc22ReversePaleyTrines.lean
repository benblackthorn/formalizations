module

public import Cyc22ReversePaleyOpposite
public import Cyc22RestCoordinates

/-! A unique complementary triple for every unordered pair of minority shifts. -/

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
  renaming reverse_three → three_points

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Paley

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Mirror

attribute [local instance] primeFact

theorem Twins.symm {D : Keys} {x y : F} (h : Twins D x y) :
    Twins D y x := fun a ha => (h a ha).symm

theorem Twins.trans {D : Keys} {x y z : F} (h : Twins D x y) (g : Twins D y z) :
    Twins D x z := fun a ha => (h a ha).trans (g a ha)

theorem Twins.out {D : Keys} {x y : F} (h : Twins D x y) (hn : x ≠ y) : x ∉ D := by
  intro hx
  have hj := h x hx
  exact hn (word_zero.mp (hj.symm.trans (word_zero.mpr rfl))).symm

/-- Three residues with identical signed digits on the selected columns. -/
@[expose] def Trine (E D : Keys) : Prop :=
  E.card = 3 ∧ ∀ x ∈ E, ∀ y ∈ E, Twins D x y

theorem trine_iff {a b : F} (hab : a ≠ b) (E : Keys) :
    Trine E {a,b} ↔ E = third a b := by
  constructor
  · rintro ⟨he,h⟩
    obtain ⟨x,y,z,hxy,_,_,hr⟩ := three_points he
    have hx : x ∈ E := by simp [hr]
    have hy : y ∈ E := by simp [hr]
    have hj := (h x hx y hy).out hxy
    have hxa : x ≠ a := by intro j; exact hj (by simp [j])
    have hxb : x ≠ b := by intro j; exact hj (by simp [j])
    have ha := word_unit hxa
    have hb := word_unit hxb
    have hi : E ⊆ box a b (word x a) (word x b) := by
      intro t ht
      exact box_mem.mpr ⟨h t ht x hx a (by simp),h t ht x hx b (by simp)⟩
    have hc := Finset.card_le_card hi
    have hm : word x b = -word x a := by
      by_contra hu
      have h0 : word x b = word x a := by omega
      rw [h0,box_eq_card hab ha] at hc
      omega
    rw [hm] at hi hc
    rw [box_opp_card hab ha] at hc
    have hn := word_unit hab
    have ht := flip a b
    have j : word x a = word a b := by split at hc <;> omega
    rw [j] at hi
    exact Finset.eq_of_subset_of_card_le (show E ⊆ third a b from hi)
      (by rw [he,third_card hab])
  rintro rfl
  refine ⟨third_card hab,?_⟩
  intro x hx y hy t ht
  obtain ⟨hx1,hx2⟩ := box_mem.mp hx
  obtain ⟨hy1,hy2⟩ := box_mem.mp hy
  simp only [Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl | rfl
  · exact hx1.trans hy1.symm
  exact hx2.trans hy2.symm

theorem trine_exists {D : Keys} (hd : D.card = 2) : ∃! E : Keys, Trine E D := by
  obtain ⟨a,b,hab,rfl⟩ := TwoDouble.two_points hd
  exact ⟨third a b,(trine_iff hab _).mpr rfl,fun E h => (trine_iff hab E).mp h⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Paley
