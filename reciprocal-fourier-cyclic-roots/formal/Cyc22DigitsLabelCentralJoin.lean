module

public import Cyc22DigitsLabelCentralRead

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.C2pNewton
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Digits.Center

open C22Incidence
open Legendre.Kary.Signed.C22PrimeNewton (primeFact)
attribute [local instance] primeFact

/-- Physical masks and leading pencil in the same orientation.
The column keys may intersect. -/
structure Obstruction (U V : Shore) (C D : Keys) : Prop where
  cols : Sides V C D
  large : C.card = majority V
  small : D.card = bandMinority V
  full : (C ∪ D).card + (C ∩ D).card = 11
  shapes : Classes (majority U) (bandMinority U) C.card D.card (C ∩ D).card
  pencil : Pencil C D (majority U) (bandMinority U)

theorem reduce_loss {q : C22ProjectiveRoot} {U V : Shore} (hu : U.card = 11)
    (hv : V.card = 11) (hf : Fits (U,V)) (ho : bandMinority U ≤ bandMinority V)
    (hk : (c22OrderedFourierMinor q U V).rank ≤ 9) :
    ∃ C D, Obstruction U V C D := by
  have hc := gate hu hv hf ho hk
  obtain ⟨C,D,hcd,hd,he⟩ := sides V
  obtain ⟨hr,hh⟩ := cover hv hcd
  refine ⟨C,D,hcd,hd,he,?_,?_,?_⟩
  · rw [hr]
    exact hh
  · rw [hr,hd,he]
    exact hc
  · let S := splitMask (p := 11) U
    have hs := leading_small S hk
    have ha : max S.a S.b = majority U := by
      rw [(Tie.sizes S).1,(Tie.sizes S).2,key_majority]
    have hb : min S.a S.b = bandMinority U := by
      rw [(Tie.sizes S).1,(Tie.sizes S).2,Tie.smaller]
    have hm : max S.a S.b ≤ (keys V 0 ∪ keys V 1).card := by
      have hw := (cover hv (C := keys V 0) (D := keys V 1) (.inl ⟨rfl,rfl⟩)).2
      rw [ha]
      rcases hc with h|h <;> omega
    have hp := oriented S hu hs hm
    rw [ha,hb] at hp
    rcases hcd with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hp
    · exact reflect hp

end C22Digits.Center

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
