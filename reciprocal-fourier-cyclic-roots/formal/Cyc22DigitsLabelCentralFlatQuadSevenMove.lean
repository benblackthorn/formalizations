module

public import Cyc22DigitsLabelCentralFlatQuadSevenProjection

import Mathlib.Data.Finset.BooleanAlgebra

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Seven

namespace Low

variable {Y T D J : Keys} {h j : F} {q : C22ProjectiveRoot} {A B : Signal}

theorem moved_card {X : Keys} (hh : h ∈ X) (hj : j ∉ X) :
    (exchange X h j).card = X.card := by
  have hm : j ∉ X.erase h := fun e => hj (Finset.mem_of_mem_erase e)
  have hx := Finset.card_pos.mpr ⟨h,hh⟩
  rw [exchange,Finset.card_insert_of_notMem hm,Finset.card_erase_of_mem hh]
  omega

theorem off_inter {X Z : Keys} (hh : h ∉ Z) (hj : j ∉ Z) :
    exchange X h j ∩ Z = X ∩ Z := by
  ext x
  simp only [exchange,Finset.mem_inter,Finset.mem_insert,Finset.mem_erase]
  grind

theorem on_inter {X Z : Keys} (hj : j ∈ Z) :
    exchange X h j ∩ Z = exchange (X ∩ Z) h j := by
  ext x
  simp only [exchange,Finset.mem_inter,Finset.mem_insert,Finset.mem_erase]
  grind

theorem same_inter {X Z : Keys} (hh : h ∈ X) (hj : j ∉ X) (hp : h ∈ Z ↔ j ∈ Z) :
    (exchange X h j ∩ Z).card = (X ∩ Z).card := by
  by_cases hz : h ∈ Z
  · rw [on_inter (h := h) (hp.mp hz)]
    exact moved_card (Finset.mem_inter.mpr ⟨hh,hz⟩) (fun e => hj (Finset.mem_inter.mp e).1)
  rw [off_inter hz (fun a => hz (hp.mpr a))]

theorem from_inter (hy : Y.card = 4) (ht : T.card = 4) (hd : D.card = 5)
    (hj : J.card = 5) (lo : 2 ≤ (D ∩ J).card) (hi : (D ∩ J).card ≤ 3) :
    Frame Y T D J := by
  have hi' := Finset.card_sdiff_add_card_inter J D
  rw [Finset.inter_comm J D] at hi'
  exact ⟨hy,ht,hd,hj,by omega,by omega⟩

theorem move_d (f : Frame Y T D J) (hh : h ∈ D) (hj : j ∉ D)
    (hp : h ∈ J ↔ j ∈ J) : Frame Y T (exchange D h j) J := by
  have hk := (key_sizes f).1
  unfold nodes at hk
  apply from_inter f.y f.t ((moved_card hh hj).trans f.d) f.j
  · rw [same_inter hh hj hp]
    omega
  rw [same_inter hh hj hp]
  omega

theorem move_j (f : Frame Y T D J) (hj : j ∈ J) (hh : h ∉ J)
    (hp : j ∈ D ↔ h ∈ D) : Frame Y T D (exchange J j h) :=
  (move_d f.swap hj hh hp).swap

theorem plus_move (w : ChannelsAt q Tᶜ Y Dᶜ J A B) (he : ft q (A+B) h = 0)
    (j : F) : ChannelsAt q Tᶜ Y (exchange D h j)ᶜ J A B := by
  refine ⟨w.left,w.right,?_,w.minus,w.nontrivial⟩
  intro x hx
  by_cases eq : x = h
  · rw [eq,he]
  apply w.plus x
  exact Finset.mem_compl.mpr fun hd => Finset.mem_compl.mp hx
    (Finset.mem_insert.mpr (.inr (Finset.mem_erase.mpr ⟨eq,hd⟩)))

theorem minus_move (w : ChannelsAt q Tᶜ Y Dᶜ J A B) (he : ft q (A-B) h = 0)
    (j : F) : ChannelsAt q Tᶜ Y Dᶜ (exchange J j h) A B := by
  refine ⟨w.left,w.right,w.plus,?_,w.nontrivial⟩
  intro x hx
  rcases Finset.mem_insert.mp hx with eq|hx'
  · rw [eq,he]
  exact w.minus x (Finset.mem_of_mem_erase hx')

theorem positive_choices (f : Frame Y T D J) (h : F) :
    ∃ a b : F, a ∉ D ∧ b ∉ D ∧ a ≠ b ∧ (h ∈ J ↔ a ∈ J) ∧ (h ∈ J ↔ b ∈ J) := by
  by_cases hj : h ∈ J
  · obtain ⟨a,b,ha,hb,hab⟩ := Finset.one_lt_card_iff.mp f.lo
    obtain ⟨aJ,aD⟩ := Finset.mem_sdiff.mp ha
    obtain ⟨bJ,bD⟩ := Finset.mem_sdiff.mp hb
    exact ⟨a,b,aD,bD,hab,iff_of_true hj aJ,iff_of_true hj bJ⟩
  have hc : 1 < (D ∪ J)ᶜ.card := by
    rw [Finset.card_compl,ZMod.card]
    have hu := Finset.card_union_add_card_inter D J
    have hr := (key_sizes f).1
    unfold nodes at hr
    have hd := f.d
    have hs := f.j
    omega
  obtain ⟨a,b,ha,hb,hab⟩ := Finset.one_lt_card_iff.mp hc
  simp only [Finset.mem_compl,Finset.mem_union,not_or] at ha hb
  exact ⟨a,b,ha.1,hb.1,hab,iff_of_false hj ha.2,iff_of_false hj hb.2⟩

end Low

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
