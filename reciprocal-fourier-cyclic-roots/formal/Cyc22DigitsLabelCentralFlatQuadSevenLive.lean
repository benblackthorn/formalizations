module

public import Cyc22DigitsLabelCentralFlatQuadSevenMove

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

/-- The leading obstruction that must still come from the singular
complex relation, on every original channel witness. -/
abbrev Leading (q : C22ProjectiveRoot) : Prop :=
  ∀ {Y T D J : Keys}, Frame Y T D J → Singular q Y T D J → signedHead D J = 0

/-- The sole candidate for an unselected negative zero. -/
@[expose] def special (D J : Keys) : F := -(total D+total J)

theorem special_swap (D J : Keys) : special J D = special D J := by
  unfold special
  rw [add_comm]

theorem initial_zero (lead : Leading q) (f : Frame Y T D J)
    (w : ChannelsAt q Tᶜ Y Dᶜ J A B) : head D J = 0 :=
  (signed_zero_iff f).mp (lead f ⟨A,B,w⟩)

private theorem at_special {x y : F} (hxy : x ≠ y)
    (h : 2*(x-y)*(total D+total J+x) = 0) : x = special D J := by
  have hz := (mul_eq_zero.mp h).resolve_left
    (mul_ne_zero (by decide : (2:F) ≠ 0) (sub_ne_zero.mpr hxy))
  unfold special
  calc
    x = (total D+total J+x) - (total D+total J) := by ring
    _ = _ := by rw [hz,zero_sub]

theorem plus_live (lead : Leading q) (f : Frame Y T D J)
    (w : ChannelsAt q Tᶜ Y Dᶜ J A B) (hh : h ∈ D) : ft q (A+B) h ≠ 0 := by
  intro he
  have hs (a : F) (ha : a ∉ D) (hp : h ∈ J ↔ a ∈ J) :
      a = special D J := by
    have ha' := initial_zero lead (move_d f hh ha hp) (plus_move w he a)
    have hc := head_positive hh ha J
    rw [ha',initial_zero lead f w,sub_zero] at hc
    exact at_special (fun e : a = h => ha (e.symm ▸ hh)) hc.symm
  obtain ⟨a,b,ha,hb,hab,pa,pb⟩ := positive_choices f h
  exact hab ((hs a ha pa).trans (hs b hb pb).symm)

theorem negative_choice (f : Frame Y T D J) (h : F) :
    ∃ j ∈ J, j ∈ D ↔ h ∈ D := by
  by_cases hd : h ∈ D
  · have hr := (key_sizes f).1
    have hc : 0 < (nodes D J).card := by omega
    obtain ⟨j,hj⟩ := Finset.card_pos.mp hc
    obtain ⟨jd,jj⟩ := Finset.mem_inter.mp hj
    exact ⟨j,jj,iff_of_true jd hd⟩
  have lo := f.lo
  have hc : 0 < (J \ D).card := by omega
  obtain ⟨j,hj⟩ := Finset.card_pos.mp hc
  obtain ⟨jj,jd⟩ := Finset.mem_sdiff.mp hj
  exact ⟨j,jj,iff_of_false jd hd⟩

theorem minus_label (lead : Leading q) (f : Frame Y T D J)
    (w : ChannelsAt q Tᶜ Y Dᶜ J A B) (hh : h ∉ J) (hz : ft q (A-B) h = 0) :
    h = special D J := by
  obtain ⟨j,hj,hp⟩ := negative_choice f h
  have hj' := initial_zero lead (move_j f hj hh hp) (minus_move w hz j)
  have hc := head_negative D hj hh
  rw [hj',initial_zero lead f w,sub_zero] at hc
  exact at_special (fun e : h = j => hh (e.symm ▸ hj)) hc.symm

theorem plus_read (lead : Leading q) (f : Frame Y T D J)
    (w : ChannelsAt q Tᶜ Y Dᶜ J A B) : live (ft q (A+B)) = D := by
  ext v
  rw [live_mem]
  exact ⟨fun hv => by
    by_contra hd
    exact hv (w.plus v (Finset.mem_compl.mpr hd)),plus_live lead f w⟩

theorem minus_read (lead : Leading q) (f : Frame Y T D J)
    (w : ChannelsAt q Tᶜ Y Dᶜ J A B) :
    live (ft q (A-B)) = Jᶜ ∨
      (special D J ∉ J ∧ ft q (A-B) (special D J) = 0 ∧
        live (ft q (A-B)) = (Jᶜ).erase (special D J)) := by
  by_cases he : ∃ h : F, h ∉ J ∧ ft q (A-B) h = 0
  · obtain ⟨h,hh,hz⟩ := he
    have hs := minus_label lead f w hh hz
    subst h
    refine Or.inr ⟨hh,hz,?_⟩
    ext v
    rw [live_mem,Finset.mem_erase,Finset.mem_compl]
    constructor
    · exact fun hm => ⟨fun a => hm (a.symm ▸ hz),fun e => hm (w.minus v e)⟩
    exact fun p h0 => p.1 (minus_label lead f w p.2 h0)
  left
  ext v
  rw [live_mem,Finset.mem_compl]
  exact ⟨fun hv hj => hv (w.minus v hj),fun hv hz => he ⟨v,hv,hz⟩⟩

end Low

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
