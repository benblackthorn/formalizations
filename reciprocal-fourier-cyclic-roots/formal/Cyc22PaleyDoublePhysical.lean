module

public import Cyc22PaleyDelayContradiction
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Digits.Center
  renaming localKey → twoCoord

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {A B : Signal}

theorem no_double_channels {X Y C D : Keys} (hx : X.card = 6) (hy : Y.card = 2)
    (hc : C.card = 5) (hd : D.card = 5) (hi : (C ∩ D).card = 1)
    (v : ChannelsAt q X Y C D A B) : False := by
  obtain ⟨y,w,hw,rfl⟩ := Finset.card_eq_two.mp hy
  obtain ⟨r,hr,hk,b⟩ := double_to_nine hc hd hi
  obtain ⟨h,k,s⟩ := b.choose
  have hn : twoCoord h k r ∈ normalKeys h k C := Finset.mem_image.mpr ⟨r,hr,rfl⟩
  have ht := shared_affine hw hx s (v.drop_negative r) (v.double_zero hr hk)
  exact no_gap_line (normalized_split s) hn
    (mul_ne_zero (sub_ne_zero.mpr hw.symm) (sub_ne_zero.mpr s.distinct.symm))
    (normalSites_size s.distinct y hx) ht

theorem physical_double_impossible {U V : Shore} (hu : U.card = 8) (hv : V.card = 10)
    (ha : majority U = 6) (hd : majority V = 5) (hr : doubles V = 1)
    (v : ChannelsAt q (keys U 0) (keys U 1) (keys V 0) (keys V 1) A B) : False := by
  have h₁ := key_total U
  have h₂ := key_majority U
  have h₃ := key_total V
  have h₄ := key_majority V
  have hi := (key_inter V).trans hr
  have he : (keys V 0).card = 5 := by omega
  have ho : (keys V 1).card = 5 := by omega
  by_cases h : (keys U 0).card = 6
  · exact no_double_channels (Y := keys U 1) h (by omega) he ho hi v
  · exact no_double_channels (X := keys U 1) (Y := keys U 0)
      (by omega) (by omega) he ho hi v.swap

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
