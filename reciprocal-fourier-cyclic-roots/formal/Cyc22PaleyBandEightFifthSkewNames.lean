module

public import Cyc22PaleyBandEightFifthCenters
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenFive

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField SevenSix

/-- Two origins, parity choices, radius and nonzero scale for the inclined family. -/
abbrev Inclined := (F × F) × (Bool × Bool) × Fin 5 × UnitKey

/-- Mask pair constructed from a signed four-point set in the inclined family. -/
@[expose] def inclinedMask (p : Inclined) : Masks :=
  labels p.1.1 p.2.1.1 p.2.1.2 (paired (fourRay p.2.2.1))
    (move p.1.2 (hollow p.2.2.2.val)) (move p.1.2 (ink p.2.2.2.val))

theorem inclined_count : Fintype.card Inclined = 24200 := by
  simp only [Inclined,Fintype.card_prod,Fintype.card_bool,
    Fintype.card_fin,ZMod.card,unit_card]

theorem inclined_mem (q : C22ProjectiveRoot) (p : Inclined) :
    inclinedMask p ∈ centered q := by
  rcases p with ⟨⟨y,z⟩,⟨b,c⟩,i,d⟩
  exact centered_original.mpr
    ⟨y,b,c,z,fourRay i,d.val,four_ray_ne i,unit_key d,rfl⟩

theorem inclined_inj (q : C22ProjectiveRoot) : Function.Injective inclinedMask := by
  rintro ⟨⟨y,z⟩,⟨b,c⟩,i,d⟩ ⟨⟨u,w⟩,⟨f,g⟩,j,e⟩ he
  have hs := (skew_supply q z (four_ray_ne i) (unit_key d)).1
  have ht := (skew_supply q w (four_ray_ne j) (unit_key e)).1
  change labels y b c (paired (fourRay i)) (move z (hollow d.val)) (move z (ink d.val)) =
    labels u f g (paired (fourRay j)) (move w (hollow e.val)) (move w (ink e.val)) at he
  obtain ⟨hy,hb,hc,hk,hh,hn⟩ := names_inj hs ht he
  obtain ⟨hz,hd⟩ := skew_recover (unit_key d) (unit_key e) hh hn
  have hed : d = e := Subtype.ext hd
  rw [hy,hz,hb,hc,paired_inj hk,hed]

theorem inclined_onto {q : C22ProjectiveRoot} {T : Masks} (h : T ∈ centered q) :
    ∃ p : Inclined, inclinedMask p = T := by
  obtain ⟨y,b,c,z,x,d,hx,hd,rfl⟩ := centered_original.mp h
  obtain ⟨i,hi⟩ := paired_rep hx
  let u : UnitKey := ⟨d,Finset.mem_erase.mpr ⟨hd,Finset.mem_univ _⟩⟩
  refine ⟨((y,z),(b,c),i,u),?_⟩
  rw [hi]; rfl

end SevenFive

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
