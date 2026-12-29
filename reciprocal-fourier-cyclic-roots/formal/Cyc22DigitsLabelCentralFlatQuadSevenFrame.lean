module

public import Cyc22DigitsLabelCentralFlatJetWindowHigh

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

/-- Original labels. Y = minority rows, T = omitted majority
rows. D = omitted positive columns; J = selected negative columns.
Neither a quotient nor a roster of orbit representatives. -/
structure Frame (Y T D J : Keys) : Prop where
  y : Y.card = 4
  t : T.card = 4
  d : D.card = 5
  j : J.card = 5
  lo : 2 ≤ (J \ D).card
  hi : (J \ D).card ≤ 3

/-- Existence of two signals satisfying the frame channel conditions. -/
abbrev Singular (q : C22ProjectiveRoot) (Y T D J : Keys) :=
  ∃ A B, ChannelsAt q Tᶜ Y Dᶜ J A B

/-- Allowed channel bins and restriction on the reverse bin of a marked frame. -/
abbrev Visibility (q : C22ProjectiveRoot) :=
  ∀ {Y T D J : Keys}, Frame Y T D J →
  ∀ {A B : Signal}, ChannelsAt q Tᶜ Y Dᶜ J A B →
    (channelBin q A B = (0,0) ∨ channelBin q A B = (0,1)) ∧
    (channelBin q A B = (0,1) →
      ∀ {C E : Signal}, ChannelsAt q Yᶜ T Jᶜ D C E → channelBin q C E = (0,0))

/-- The convention of place is true for majority parity zero,
false for majority parity one. -/
abbrev face (b c : Bool) (Y T D J : Keys) : Masks :=
  (pairedRow b T Y,place c Dᶜ J)

theorem face_swap (b c : Bool) (Y T D J : Keys) :
    other (face b c Y T D J) = face (!b) (!c) T Y J D := by
  simp only [face,other,paired_swap,place_flip,compl_compl]

theorem Frame.swap (h : Frame Y T D J) : Frame T Y J D := by
  have ha := Finset.card_sdiff_add_card_inter J D
  have hb := Finset.card_sdiff_add_card_inter D J
  rw [Finset.inter_comm D J] at hb
  obtain ⟨hy,ht,hd,hj,lo,hi⟩ := h
  exact ⟨ht,hy,hj,hd,by omega,by omega⟩

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
