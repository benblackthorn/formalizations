module

public import Cyc22DigitsLabelCentralFlatQuadSevenShape
public import Cyc22DigitsLabelCentralFlatQuadDPath
public import Cyc22DigitsLabelCentralFlatQuadRecover
public import Cyc22DigitsLabelCentralFlatJetDuoOther

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (Sides sides cover)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Seven

variable {q : C22ProjectiveRoot} {Y T D J : Keys} {A B : Signal} {p : Masks}
  {b c : Bool} {U V : Shore}

theorem Frame.face_mem (h : Frame Y T D J) (b c : Bool) :
    face b c Y T D J ∈ sectorMasks q 7 ↔ Singular q Y T D J := by
  obtain ⟨hu,hb⟩ := four_data b h.t h.y
  obtain ⟨hv,he,hr⟩ := h.columns c
  have hk := channels_iff (q := q) hu hv (h.fits b c) (place_sides b Tᶜ Y)
    (place_sides c Dᶜ J)
  rw [face,seven_gate]
  exact ⟨fun a => hk.mp a.2.2.2.2.2.2,
    fun a => ⟨hu,hb,hv,he,by rw [hr]; exact h.lo,by rw [hr]; exact h.hi,hk.mpr a⟩⟩

theorem Frame.face_bin (h : Frame Y T D J) (b c : Bool)
    (w : ChannelsAt q Tᶜ Y Dᶜ J A B) :
    lineBin q (face b c Y T D J) = channelBin q A B :=
  (rank_bin (four_data b h.t h.y).1 (h.columns c).1 (h.fits b c)
    (place_sides b Tᶜ Y) (place_sides c Dᶜ J) w).2.2

theorem Frame.paired (h : Frame Y T D J) (w : Singular q Y T D J) :
    Singular q T Y J D := by
  have hm := other_sector ((h.face_mem true true).mpr w)
  rw [face_swap] at hm
  exact (h.swap.face_mem _ _).mp hm

theorem enter (hp : p ∈ sectorMasks q 7) :
    ∃ b c Y T D J, Frame Y T D J ∧ Singular q Y T D J ∧ face b c Y T D J = p := by
  obtain ⟨U,V⟩ := p
  obtain ⟨hu,hb,hv,he,hl,hh,_⟩ := seven_gate.mp hp
  obtain ⟨b,T,Y,ht,hy,hu'⟩ := decode_four hu hb
  obtain ⟨C,J,hC,hc,hj⟩ := sides V
  obtain ⟨c,hv'⟩ := place_exact hC
  have hc' := (split_numbers V).1
  have hd : (Cᶜ).card = 5 := by rw [Finset.card_compl,ZMod.card]; omega
  have hr := (cover hv hC).1
  have hn : (J \ Cᶜ).card = doubles V := by
    rw [← project_inter,compl_compl,hr]
  have h : Frame Y T Cᶜ J := ⟨hy,ht,hd,hj.trans he,by omega,by omega⟩
  have hf : face b c Y T Cᶜ J = (U,V) := by rw [face,compl_compl,hu',hv']
  exact ⟨b,c,Y,T,Cᶜ,J,h,(h.face_mem b c).mp (by rw [hf]; exact hp),hf⟩

/-- Both parity choices and all four labelled sets are recovered
from the ordered physical pair. -/
theorem face_unique {b' c' : Bool} {Y' T' D' J' : Keys}
    (h : Frame Y T D J) (k : Frame Y' T' D' J')
    (he : face b c Y T D J = face b' c' Y' T' D' J') :
    b = b' ∧ c = c' ∧ Y = Y' ∧ T = T' ∧ D = D' ∧ J = J' := by
  obtain ⟨hb,ht,hy⟩ :=
    place_unique (d := b) (e := b') (strict_four h.y h.t) (strict_four k.y k.t)
      (congrArg Prod.fst he)
  obtain ⟨hc,hd,hj⟩ :=
    place_unique (d := c) (e := c') h.strict k.strict (congrArg Prod.snd he)
  refine ⟨hb,hc,hy,?_,?_,hj⟩
  · simpa only [compl_compl] using congrArg (fun S : Keys => Sᶜ) ht
  simpa only [compl_compl] using congrArg (fun S : Keys => Sᶜ) hd

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
