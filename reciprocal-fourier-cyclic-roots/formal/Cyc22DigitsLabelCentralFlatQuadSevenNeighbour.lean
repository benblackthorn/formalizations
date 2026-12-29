module

public import Cyc22DigitsLabelCentralFlatQuadSevenPencil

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

variable {Y T D J : Keys} {q : C22ProjectiveRoot} {A B : Signal} {h j : F}

theorem replacement_key (lead : Leading q) (f : Frame Y T D J)
    (w : Singular q Y T D J) (hj : j ∈ J) (hh : h ∉ J) (hp : j ∈ D ↔ h ∈ D)
    (w' : Singular q Y T D (exchange J j h)) : h = special D J := by
  have hm := move_j f hj hh hp
  have ho := (signed_zero_iff f).mp (lead f w)
  have hn := (signed_zero_iff hm).mp (lead hm w')
  have he := head_negative D hj hh
  rw [ho,hn,sub_zero] at he
  have hne : h ≠ j := fun e => hh (e.symm ▸ hj)
  have hv := (mul_eq_zero.mp he.symm).resolve_left
    (mul_ne_zero (by decide : (2:F) ≠ 0) (sub_ne_zero.mpr hne))
  unfold special
  calc
    _ = total D + total J + h - (total D + total J) := by ring
    _ = _ := by rw [hv,zero_sub]

/-- A test on one specified replacement. The two comparison
replacements used in the contradiction preserve double count;
the input neighbour need not have that same count. -/
theorem neighbour_iff (lead : Leading q) (f : Frame Y T D J)
    (w : ChannelsAt q Tᶜ Y Dᶜ J A B) (hj : j ∈ J) (h : F) :
    Singular q Y T D (exchange J j h) ↔ ft q (A-B) h = 0 := by
  constructor
  · rintro ⟨C,E,w'⟩
    by_contra hn
    have unique (a : F) (ha : a ∉ J) (hp : j ∈ D ↔ a ∈ D) : a = special D J :=
      replacement_key lead f ⟨A,B,w⟩ hj ha hp (pencil w w' hn a)
    obtain ⟨a,b,ha,hb,hab,pa,pb⟩ := positive_choices f.swap j
    exact hab ((unique a ha pa).trans (unique b hb pb).symm)
  · intro hz
    exact ⟨A,B,minus_move w hz j⟩

/-- The defect test on the same ordered signals and designated
candidate key. The guard excludes an already selected key. -/
theorem defect_iff_neighbour (jet : Jets q) (rows : Rows q)
    (f : Frame Y T D J) (w : ChannelsAt q Tᶜ Y Dᶜ J A B) (hj : j ∈ J)
    (hh : special D J ∉ J) :
    channelBin q A B = (0,1) ↔ Singular q Y T D (exchange J j (special D J)) := by
  rw [neighbour_iff jet.leading f w hj,bin_read jet rows f w]
  have hc : Jᶜ.card = 6 := by
    rw [Finset.card_compl,ZMod.card,f.j]
  rcases minus_read jet.leading f w with he | ⟨_,hz,he⟩
  · have hl : special D J ∈ live (ft q (A-B)) := by
      rw [he]
      exact Finset.mem_compl.mpr hh
    rw [he,hc]
    exact iff_of_false (by decide) (live_mem.mp hl)
  rw [he,Finset.card_erase_of_mem (Finset.mem_compl.mpr hh),hc]
  exact iff_of_true (by decide) hz

end Low

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
