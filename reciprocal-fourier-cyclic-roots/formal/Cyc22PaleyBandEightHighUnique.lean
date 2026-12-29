module

public import Cyc22PaleyBandEightHighSound

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenSix

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField

open BandSeven.Parity

theorem form_unique {a b : Form} (hk : omittedRow a = omittedRow b)
    (hh : holesAt a = holesAt b) (hn : pairAt a = pairAt b) : a = b := by
  have he : key a = key b := code_inj hk
  have hg : gap a = gap b := triple_inj hh
  rcases a with ⟨⟨e,m⟩,i,j⟩|⟨m,i⟩ <;> rcases b with ⟨⟨f,n⟩,r,s⟩|⟨n,r⟩
  · change i = r at hg
    subst r
    have hj : j.val = s.val := dyad_inj hn
    have hj' : j = s := Subtype.ext hj
    subst s
    simp [key,flat] at he
    rw [he.1,he.2]
  · simp [key,flat,oblique] at he
  · simp [key,flat,oblique] at he
  · change i = r at hg
    simp [key,oblique] at he
    rw [he,hg]

theorem physical_inj : Function.Injective physical := by
  rintro ⟨⟨y,z⟩,⟨b,c⟩,a⟩ ⟨⟨x,w⟩,⟨f,g⟩,e⟩ he
  change labels y b c (omittedRow a) (move z (holesAt a)) (move z (pairAt a)) =
    labels x f g (omittedRow e) (move w (holesAt e)) (move w (pairAt e)) at he
  obtain ⟨hx,hb,hc,hk,hh,hn⟩ := labels_inj (translated a z) (translated e w) he
  obtain ⟨hz,hd⟩ := midpoint_unique (small_ne a) (small_ne e) hn
  subst w
  have ha := form_unique hk (move_inj hh) hd
  rw [hx,hb,hc,ha]

end SevenSix

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
