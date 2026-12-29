module

public import Cyc22DigitsLabelCentralFlatRows
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open C22Digits.Center (entry)
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable (q : C22ProjectiveRoot) (h : F) (d : Bool) {s t y z : F}

/-- Major signal synthesized from the target of a two-site response. -/
abbrev majorWave (q : C22ProjectiveRoot) (h : F) (d : Bool) (y z s : F) :=
  synth q (target (tone d) h (response q h (tone d) y z s))

/-- Minor signal synthesized directly from a two-site response. -/
abbrev minorWave (q : C22ProjectiveRoot) (h : F) (d : Bool) (y z s : F) :=
  synth q (response q h (tone d) y z s)

/-- Use the explicit relation and the same ordered cap. In
particular the handoff to lineBin never chooses another word. -/
theorem ordered_rank_bin (b c : Bool) (hst : s ≠ t) (hyz : y ≠ z) (hs : same y z t s) :
    (c22OrderedFourierMinor q (pairedRow b {s,t} {y,z}) (physicalColumn (c,h,d))).rank = 10 ∧
    loss q (sites (pairedRow b {s,t} {y,z},physicalColumn (c,h,d))) = 1 ∧
    lineBin q (pairedRow b {s,t} {y,z},physicalColumn (c,h,d)) =
      channelBin q (majorWave q h d y z s) (minorWave q h d y z s) := by
  have ht := Finset.card_pair hst
  have hy := Finset.card_pair hyz
  have hm := paired_data b ht hy
  have hc := physical_data (c,h,d)
  exact rank_bin hm.1 hc.1 (paired_fit b (c,h,d) ht hy)
    (place_sides b ({s,t} : Keys)ᶜ {y,z}) (place_sides c (palette h d)ᶜ (palette h d))
    (response_channels q h d hyz hs)

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
