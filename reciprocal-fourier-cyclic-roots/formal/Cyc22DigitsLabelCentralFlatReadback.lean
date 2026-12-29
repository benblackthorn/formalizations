module

public import Cyc22DigitsLabelCentralFlatOrient

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open C22Digits.Center (Sides)
open Legendre.Kary.Signed.C22PrimeNewton (primeFact)
attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {U V : Shore} {X Y C D : Keys} {A B : Signal}

/-- Remaining support counts for the two Fourier channels. -/
@[expose] def channelBin (q : C22ProjectiveRoot) (A B : Signal) : ℕ × ℕ :=
  (11 - ((live A).card + (live B).card),
    11 - ((live (ft q (A+B))).card + (live (ft q (A-B))).card))

/-- A nontrivial channel solution on the original masks attains
the cap. Both deletion counts come from that same solution. -/
theorem rank_bin (hu : U.card = 11) (hv : V.card = 11) (hf : Fits (U,V))
    (hX : Sides U X Y) (hC : Sides V C D) (w : ChannelsAt q X Y C D A B) :
    (c22OrderedFourierMinor q U V).rank = 10 ∧
    loss q (sites (U,V)) = 1 ∧ lineBin q (U,V) = channelBin q A B := by
  obtain ⟨v,hv',hr,hc⟩ := trace_channels hX hC w
  obtain ⟨hk,hl⟩ := word_ten hu hv hf hv'
  refine ⟨hk,hl,?_⟩
  rw [line_word hv' hl,hr,hc]
  rfl

/-- Both directions use the specified parity placement. -/
theorem channels_iff (hu : U.card = 11) (hv : V.card = 11) (hf : Fits (U,V))
    (hX : Sides U X Y) (hC : Sides V C D) :
    (c22OrderedFourierMinor q U V).rank = 10 ↔
      ∃ A B, ChannelsAt q X Y C D A B := by
  constructor
  · exact fun h => recover_channels hX hC (by omega)
  · rintro ⟨A,B,w⟩
    exact (rank_bin hu hv hf hX hC w).1

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
