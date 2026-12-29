module

public import Cyc22PaleySevenFiveSites

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.ChannelsAt
  renaming exchange → flip_colours
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SixField
  renaming normD → ends

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.SevenField

namespace FiveSide

variable {q : C22ProjectiveRoot} {R P N : Keys} {y d : F} {A B : Signal}

/-- The two possible centered layer families. The off-center
alternative retains its own actual transport, but cannot count. -/
abbrev Located (q : C22ProjectiveRoot) (R P N : Keys) :=
  (∃ (b : Bool) (z l g : F) (L : Line q g R),
    l ≠ 0 ∧ g ≠ 0 ∧ P = red b z l ∧ N = blue b z l ∧ (Fixed L ∨ Shared L 0)) ∨
  (∃ (g : F) (L : Line q g R), g ≠ 0 ∧ (Shared L 4 ∨ Shared L 5))

theorem noncentral {z l h : F} (hd : d ≠ 0) (hl : l ≠ 0) (hh : h = 4 ∨ h = 5)
    (v : ChannelsAt q (liftRows y d R) (liftRows y d ends) P N A B)
    (hm : max (liftRows y d R).card (liftRows y d ends).card ≤ (P ∪ N).card)
    (hp : P = tag z l h) (hn : N = tag z (-l) (-h)) :
    ∃ (g : F) (L : Line q g R), g ≠ 0 ∧ (Shared L 4 ∨ Shared L 5) := by
  obtain ⟨L,w⟩ := read_line z l hd v hm
  rw [hp,hn] at w
  refine ⟨_,L,mul_ne_zero hd hl,?_⟩
  rcases hh with rfl | rfl
  · exact Or.inl (shared_sites w)
  exact Or.inr (shared_sites w)

theorem shared_location {z l h : F} (hd : d ≠ 0) (hl : l ≠ 0) (hh : Reserved h)
    (v : ChannelsAt q (liftRows y d R) (liftRows y d ends) P N A B)
    (hm : max (liftRows y d R).card (liftRows y d ends).card ≤ (P ∪ N).card)
    (hp : P = tag z l h) (hn : N = tag z (-l) (-h)) :
    Located q R P N := by
  rcases hh with rfl | he
  · obtain ⟨L,w⟩ := read_line z l hd v hm
    rw [hp,hn] at w
    refine Or.inl ⟨true,z,l,_,L,hl,mul_ne_zero hd hl,?_,?_,Or.inr (shared_sites w)⟩
    · rw [hp,tag_center]
    rw [hn,neg_zero,tag_center,blue]
  right
  by_cases hf : h = 4 ∨ h = 5
  · exact noncentral hd hl hf v hm hp hn
  have hh : -h = 4 ∨ -h = 5 := by
    rcases he with h₀ | h₀ | h₀ | h₀
    · exact (hf (Or.inl h₀)).elim
    · exact (hf (Or.inr h₀)).elim
    · exact Or.inl (by rw [h₀,neg_neg])
    exact Or.inr (by rw [h₀,neg_neg])
  rw [Finset.union_comm] at hm
  exact noncentral hd (neg_ne_zero.mpr hl) hh (flip_colours v) hm hn
    (by rw [neg_neg,neg_neg]; exact hp)

theorem located (hd : d ≠ 0) (hr : R.card = 5) (he : P.card = 4) (ho : N.card = 4)
    (hi : (P ∩ N).card ≤ 1) (h : SixField.Fault 5 2 P N)
    (v : ChannelsAt q (liftRows y d R) (liftRows y d ends) P N A B) : Located q R P N := by
  have hm : max (liftRows y d R).card (liftRows y d ends).card ≤ (P ∪ N).card := by
    have ht := Finset.card_union_add_card_inter P N
    have h₂ : ends.card = 2 := by decide
    simp only [liftRows,Finset.card_image_of_injective _ (SixField.affine_inj y hd),hr,h₂]
    omega
  by_cases h₀ : (P ∩ N).card = 0
  · have hx := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h₀)
    obtain ⟨z,l,hl,hp,hn⟩ := disjoint_chart he ho hx h
    obtain ⟨L,w⟩ := read_line z l hd v hm
    rw [hp,hn] at w
    exact Or.inl ⟨false,z,l,_,L,hl,mul_ne_zero hd hl,hp,hn,Or.inl (fixed_sites w)⟩
  obtain ⟨z,l,b,hl,hb,hp,hn⟩ := overlap_chart he ho (by omega) h
  exact shared_location hd hl hb v hm hp hn

end FiveSide

end C22Incidence.SevenField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
