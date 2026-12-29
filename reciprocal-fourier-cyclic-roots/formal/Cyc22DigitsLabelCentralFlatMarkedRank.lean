module

public import Cyc22DigitsLabelCentralFlatMarkedSize
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {N : Keys} {u v s t y z : F}

/-- Major signal synthesized using the requested value at the given site. -/
abbrev offerMajor (q : C22ProjectiveRoot) (N : Keys) (u v y z s : F) :=
  supply q v N (pulseAt q u y z) (request q N u v y z s)

/-- Minor signal synthesized from the two-wave difference. -/
abbrev offerMinor (q : C22ProjectiveRoot) (u y z : F) := synth q (pulseAt q u y z)

/-- The omitted pair imposes one complex equality, sufficient
because the reconstructed words satisfy every original channel. -/
theorem marked_iff (q : C22ProjectiveRoot) (b c : Bool) (m : InBand u v N)
    (hst : s ≠ t) (hyz : y ≠ z) :
    (pairedRow b {s,t} {y,z},markedColumn c u v N) ∈ sectorMasks q 1 ↔
      request q N u v y z s = request q N u v y z t := by
  have ht := Finset.card_pair hst
  have hy := Finset.card_pair hyz
  have hu := (paired_data b ht hy).1
  have hv := (marked_data c m).1
  rw [marked_gate q b c m ht hy,channels_iff hu hv (marked_fit b c m ht hy)
    (place_sides b ({s,t} : Keys)ᶜ {y,z}) (place_sides c (bright v N) (dark u N))]
  constructor
  · rintro ⟨A,B,w⟩
    exact request_eq m.toMarks hyz hst w
  · exact fun h => ⟨_,_,supplied_channels m.toMarks hyz h⟩

theorem marked_rank_bin (b c : Bool) (m : InBand u v N) (hst : s ≠ t) (hyz : y ≠ z)
    (he : request q N u v y z s = request q N u v y z t) :
    let p := (pairedRow b {s,t} {y,z},markedColumn c u v N)
    (c22OrderedFourierMinor q p.1 p.2).rank = 10 ∧ loss q (sites p) = 1 ∧
      lineBin q p = channelBin q (offerMajor q N u v y z s) (offerMinor q u y z) := by
  have ht := Finset.card_pair hst
  have hy := Finset.card_pair hyz
  exact rank_bin (paired_data b ht hy).1 (marked_data c m).1 (marked_fit b c m ht hy)
    (place_sides b ({s,t} : Keys)ᶜ {y,z}) (place_sides c (bright v N) (dark u N))
    (supplied_channels m.toMarks hyz he)

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
