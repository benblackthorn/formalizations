module

public import Cyc22ReversePaleyExtremal

/-! The zero-diagonal case is excluded, not assumed away. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Paley

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Mirror

attribute [local instance] primeFact

variable {E D : Keys} {x y z : F}

theorem Flat.apart (h : Flat E D) (he : E.card = 4) (hd : D.card = 3) :
    Disjoint E D := by
  apply Finset.disjoint_left.mpr
  intro a ha' ha
  obtain ⟨x,hx,y,hy,hxa,hya,hne⟩ := h.diagonal_vary he hd ha ha'
  have hc : (D.erase a).card = 2 := by rw [Finset.card_erase_of_mem ha,hd]
  obtain ⟨b,c,hbc,hf⟩ := TwoDouble.two_points hc
  have hb : b ∈ D.erase a := by simp [hf]
  have hj : c ∈ D.erase a := by simp [hf]
  obtain ⟨hba,hb'⟩ := Finset.mem_erase.mp hb
  obtain ⟨hca,hc'⟩ := Finset.mem_erase.mp hj
  have hs : E ⊆ box b c (word a b) (word a c) := by
    intro e hel
    exact box_mem.mpr
      ⟨h.diagonal_constant ha ha' hb' hba.symm hx hy hxa hya hne e hel,
       h.diagonal_constant ha ha' hc' hca.symm hx hy hxa hya hne e hel⟩
  have hu := (Finset.card_le_card hs).trans
    (column_limit hbc (word_unit hba.symm) (word_unit hca.symm))
  omega

theorem Flat.separating (h : Flat E D) (he : E.card = 4) (hd : D.card = 3) :
    ∃ x ∈ E, ∃ y ∈ E, ∃ a ∈ D, word x a ≠ word y a := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < E.card by omega)
  have hout := Finset.disjoint_left.mp (h.apart he hd) hx
  by_contra hn
  have hs : ∀ y ∈ E, Twins D x y := by
    intro y hy a ha
    by_contra hf
    exact hn ⟨x,hx,y,hy,a,ha,hf⟩
  have hb := twin_bound hd hout hs
  omega

theorem Flat.cover (h : Flat E D) (he : E.card = 4) (hd : D.card = 3)
    (hx : x ∈ E) (hy : y ∈ E) {a : F} (ha : a ∈ D) (hn : word x a ≠ word y a)
    (hz : z ∈ E) : Twins D x z ∨ Twins D y z := by
  have hf := Finset.disjoint_left.mp (h.apart he hd)
  have hj (e : F) (hb : e ∈ E) : word e a = 1 ∨ word e a = -1 :=
    word_unit (fun eq => hf hb (eq.symm ▸ ha))
  have h1 := hj x hx
  have h2 := hj y hy
  have h3 := hj z hz
  by_cases hs : word z a = word x a
  · exact Or.inl (h.same ha hx hy hz hn.symm hs)
  exact Or.inr (h.same ha hy hx hz hn (by omega))

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Paley
