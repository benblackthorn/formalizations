module

public import Cyc22DigitsLabelCentralFlatQuadSevenOpposite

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

variable {Y T D J : Keys} {q : C22ProjectiveRoot} {A B C E : Signal} {h : F}

/-- The slope of two actual exchanges on one side. -/
theorem extra_slope (jet : Jets q) (f : Frame Y T D J)
    (w : ChannelsAt q Tᶜ Y Dᶜ J A B) (hh : h ∉ J) (hd : h ∉ D)
    (hz : ft q (A-B) h = 0) : 3*spread Y + 5*spread T = 0 := by
  rcases (key_sizes f).1 with hn|hn
  · exact (two_no_extra jet f w hh hd hz hn).elim
  obtain ⟨a,b,ha,hb,hab⟩ := Finset.one_lt_card_iff.mp
    (by omega : 1 < (nodes D J).card)
  have h1 := singleton_law jet f w hh hd hz hn ha
  have h2 := singleton_law jet f w hh hd hz hn hb
  apply mul_left_cancel₀ (sub_ne_zero.mpr hab)
  rw [mul_zero]
  calc
    _ = ((2*(h+(total J-a))-5*(total (nodes D J)-a))*spread Y +
          (2*total D-5*(total (nodes D J)-a))*spread T) -
        ((2*(h+(total J-b))-5*(total (nodes D J)-b))*spread Y +
          (2*total D-5*(total (nodes D J)-b))*spread T) := by ring
    _ = 0 := by rw [h1,h2,sub_zero]

/-- The same labelled defect cannot occur on the true simultaneous
complement. The two line witnesses need not be normalized alike. -/
theorem no_common (jet : Jets q) (f : Frame Y T D J)
    (w : ChannelsAt q Tᶜ Y Dᶜ J A B) (w' : ChannelsAt q Yᶜ T Jᶜ D C E)
    (hh : h ∉ J) (hd : h ∉ D) (hz : ft q (A-B) h = 0)
    (hz' : ft q (C-E) h = 0) : False := by
  have h1 := extra_slope jet f w hh hd hz
  have h2 := extra_slope jet f.swap w' hd hh hz'
  have bad : 16*spread Y = 0 := by
    calc
      _ = 5*(3*spread T + 5*spread Y) - 3*(3*spread Y + 5*spread T) := by ring
      _ = 0 := by rw [h1,h2]; ring
  exact mul_ne_zero (by decide : (16:F) ≠ 0) (spread_nonzero f.y) bad

theorem other_full (jet : Jets q) (f : Frame Y T D J)
    (w : ChannelsAt q Tᶜ Y Dᶜ J A B) (w' : ChannelsAt q Yᶜ T Jᶜ D C E)
    (hh : h ∉ J) (hz : ft q (A-B) h = 0) :
    live (ft q (C-E)) = Dᶜ := by
  have he := minus_label jet.leading f w hh hz
  rcases minus_read jet.leading f.swap w' with done | ⟨hd,hz',_⟩
  · exact done
  rw [special_swap,← he] at hd hz'
  exact (no_common jet f w w' hh hd hz hz').elim

/-- Remaining row-side input isolated at the original channel level. -/
abbrev Rows (q : C22ProjectiveRoot) : Prop :=
  ∀ {Y T D J : Keys}, Frame Y T D J → ∀ {A B : Signal},
    ChannelsAt q Tᶜ Y Dᶜ J A B → live A = Tᶜ ∧ live B = Y

theorem bin_read (jet : Jets q) (rows : Rows q) (f : Frame Y T D J)
    (w : ChannelsAt q Tᶜ Y Dᶜ J A B) :
    channelBin q A B = (0,11 - (5 + (live (ft q (A-B))).card)) := by
  obtain ⟨ha,hb⟩ := rows f w
  rw [channelBin,ha,hb,plus_read jet.leading f w,Finset.card_compl,
    ZMod.card,f.t,f.y,f.d]

theorem on_rows (jet : Jets q) (rows : Rows q) : Visibility q := by
  intro Y T D J f A B w
  have zj := bin_read jet rows f w
  have hc : Jᶜ.card = 6 := by
    rw [Finset.card_compl,ZMod.card,f.j]
  rcases minus_read jet.leading f w with full | ⟨hh,hz,hm⟩
  · rw [full,hc] at zj
    have h0 : channelBin q A B = (0,0) := zj
    refine ⟨.inl h0, ?_⟩
    intro h1
    rw [h0] at h1
    exact False.elim ((by decide : ((0,0):ℕ×ℕ) ≠ (0,1)) h1)
  rw [hm,Finset.card_erase_of_mem (Finset.mem_compl.mpr hh),hc] at zj
  refine ⟨.inr zj,?_⟩
  intro _ C E w'
  rw [bin_read jet rows f.swap w',other_full jet f w w' hh hz,Finset.card_compl,
    ZMod.card,f.d]

end Low

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
