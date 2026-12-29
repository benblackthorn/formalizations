module

public import Cyc22ReversePaleyFibres

/-! Exactly two sites of either same-sign type for distinct shifts. -/

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane
  renaming tone_neg → tone_opp

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Paley

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Mirror

attribute [local instance] primeFact

/-- Intersection of two prescribed signed-digit fibres. -/
abbrev box (a b : F) (n l : ℤ) : Keys := fibre a n ∩ fibre b l

theorem box_mem {a b x : F} {n l : ℤ} :
    x ∈ box a b n l ↔ word x a = n ∧ word x b = l := by
  simp only [box,Finset.mem_inter,mem_fibre]

theorem box_reflect (a b : F) :
    (box a b 1 1).image (fun x => a+b-x) = box a b (-1) (-1) := by
  have he (x : F) : word (a+b-x) a = -word x b := by
    rw [word,show a+b-x-a = -(x-b) by ring,tone_opp,word]
  have hf (x : F) : word (a+b-x) b = -word x a := by
    rw [word,show a+b-x-b = -(x-a) by ring,tone_opp,word]
  ext y
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hx1,hx2⟩ := box_mem.mp hx
    exact box_mem.mpr ⟨by rw [he,hx2],by rw [hf,hx1]⟩
  intro h
  obtain ⟨hy1,hy2⟩ := box_mem.mp h
  refine Finset.mem_image.mpr ⟨a+b-y,?_,by ring⟩
  exact box_mem.mpr ⟨by rw [he,hy2,neg_neg],by rw [hf,hy1,neg_neg]⟩

theorem box_eq_card {a b : F} (hab : a ≠ b) {n : ℤ} (hn : n = 1 ∨ n = -1) :
    (box a b n n).card = 2 := by
  have hi : Function.Injective (fun x : F => a+b-x) := by
    intro x y h
    linear_combination -h
  have he : (box a b (-1) (-1)).card = (box a b 1 1).card := by
    rw [← box_reflect,Finset.card_image_of_injective _ hi]
  have hd : Disjoint (box a b 1 1) (box a b (-1) (-1)) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have ha := (box_mem.mp hx).1
    have hb := (box_mem.mp hy).1
    omega
  obtain ⟨m,h,hh,ha,hb⟩ := split_pair hab
  have hc : box a b 1 1 ∪ box a b (-1) (-1) = stencil m h := by
    ext x
    have hx : x ∈ stencil m h ↔ word x a = word x b := by
      rw [ha,hb,stencil_eq hh]
    rw [hx,Finset.mem_union,box_mem,box_mem]
    constructor
    · rintro (⟨hy,hz⟩ | ⟨hy,hz⟩) <;> exact hy.trans hz.symm
    intro hj
    have hxa : x ≠ a := by
      intro haa
      exact hab (haa.symm.trans (word_zero.mp (hj.symm.trans (word_zero.mpr haa))))
    rcases word_unit hxa with j | j
    · exact Or.inl ⟨j,hj.symm.trans j⟩
    exact Or.inr ⟨j,hj.symm.trans j⟩
  have hj := stencil_card m hh
  rw [← hc,Finset.card_union_of_disjoint hd] at hj
  rcases hn with rfl | rfl <;> omega

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Paley
