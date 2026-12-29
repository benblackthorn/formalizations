module

public import Cyc22PaleySixFieldLift
public import Cyc22PaleySixFieldCases
public import Cyc22PaleySixFieldForward
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SixField

theorem forward_41 {q : C22ProjectiveRoot} {M C D : Keys} {w : F} {A B : Signal}
    (g : ChannelsAt q M {w} C D A B) (hm : M.card = 5)
    (hc : C.card = 4) (hd : D.card = 3) (f : Face 5 C D) : False := by
  obtain ⟨h,d,hs,he,hv⟩ := quartic_chart hd hc (turn_face f)
  rw [he,hv] at g
  exact no_outer g hm hs

theorem forward_51 {q : C22ProjectiveRoot} {M N C D : Keys} {A B : Signal}
    (g : ChannelsAt q M N C D A B) (hm : M.card = 5) (hn : N.card = 1)
    (hs : C.card+D.card = 7) (ha : max C.card D.card = 4) (f : Face 5 C D) : False := by
  obtain ⟨w,rfl⟩ := Finset.card_eq_one.mp hn
  by_cases h : C.card = 4
  · exact forward_41 g hm h (by omega) f
  · exact forward_41 g.exchange hm (by omega) (by omega) (turn_face f)

theorem exclude_first {q : C22ProjectiveRoot} {U V : Shore}
    (hu : U.card = 6) (hv : V.card = 7)
    (hr : (c22OrderedFourierMinor q U V).rank = 5)
    (ha : majority U = 5) (hc : majority V = 4) (hd : doubles V = 0) : False := by
  have ht := key_total U
  have hk := key_majority U
  have hs := forward_face hu hv ha hd hc hr
  obtain ⟨A,B,g⟩ := physical_channels (q := q) (U := U) (V := V) (by omega)
  have he := (key_total V).trans hv
  have hm := (key_majority V).trans hc
  by_cases h : (keys U 0).card = 5
  · exact forward_51 g h (by omega) he hm hs
  · exact forward_51 g.swap (by omega) (by omega) he hm hs

end SixField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
