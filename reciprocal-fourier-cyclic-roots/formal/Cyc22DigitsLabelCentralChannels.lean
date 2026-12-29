module

public import Cyc22CapChannels
import Cyc22CapPhysical
import Cyc22SixPowerOrient
public import Cyc22DigitsLabelCentralHoleGrid
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.C2pNewton
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Digits.Center

open C22Incidence
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {U V : Shore} {X Y C D : Keys}
variable {A B : Signal} {y z : F}

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixPower
  renaming exchange_columns → flip_columns

/-- Existence of two Fourier channels supported on the prescribed sets. -/
abbrev PairChannels (q : C22ProjectiveRoot) (X C D : Keys) (y z : F) : Prop :=
  ∃ A B, ChannelsAt q X {y,z} C D A B

/-- Delete exactly the third minority frequency. Keep all eight
majority sites and the entire original V; the transformed sign
conventions are real involutions, not a replacement of q. -/
theorem pair_channels (hx : X.card = 8) (hr : Sides U X Y) (hc : Sides V C D)
    (hk : (c22OrderedFourierMinor q U V).rank ≤ 9) (hy : y ∈ Y) (hz : z ∈ Y)
    (hyz : y ≠ z) : PairChannels q X C D y z := by
  suffices PairChannels q X (keys V 0) (keys V 1) y z by
    obtain ⟨A,B,w⟩ := this
    rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨A,B,w⟩
    · exact ⟨A,-B,flip_columns w⟩
  have hs : ({y,z} : Keys) ⊆ Y :=
    Finset.insert_subset_iff.mpr ⟨hy,Finset.singleton_subset_iff.mpr hz⟩
  have hw {W : Shore} (hW : W ⊆ U) (hn : W.card = 10) :
      ∃ A B, ChannelsAt q (keys W 0) (keys W 1) (keys V 0) (keys V 1) A B := by
    apply physical_channels
    have ht := (submask_rank q hW (Finset.Subset.refl V)).trans hk
    omega
  rcases hr with ⟨h₀,h₁⟩|⟨h₁,h₀⟩
  · obtain ⟨W,hW,ha,hb⟩ := restrict_keys (U := U) (X := X) (Y := {y,z})
      (by rw [h₀]) (by rw [h₁]; exact hs)
    obtain ⟨A,B,w⟩ := hw hW (by rw [← key_total W,ha,hb,hx,Finset.card_pair hyz])
    rw [ha,hb] at w
    exact ⟨A,B,w⟩
  · obtain ⟨W,hW,ha,hb⟩ := restrict_keys (U := U) (X := {y,z}) (Y := X)
      (by rw [h₀]; exact hs) (by rw [h₁])
    obtain ⟨A,B,w⟩ := hw hW (by rw [← key_total W,ha,hb,hx,Finset.card_pair hyz])
    rw [ha,hb] at w
    exact ⟨B,A,w.swap⟩

end C22Digits.Center

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
