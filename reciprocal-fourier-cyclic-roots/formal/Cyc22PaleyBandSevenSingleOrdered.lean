module

public import Cyc22PaleyBandSevenSingleRawCircuit
public import Cyc22PaleyBandSevenSingleSubtraction
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace Single

open SevenField

namespace Factor

theorem place_stats (b : Bool) (S T : Keys) :
    (place b S T).card = S.card + T.card ∧
    majority (place b S T) = max S.card T.card ∧
    doubles (place b S T) = (S ∩ T).card := by
  rw [← key_majority,← key_inter]
  cases b
  · simp [place,pack_size,pack_even,pack_odd]
  · simp [place,pack_size,pack_even,pack_odd,Nat.add_comm,max_comm,Finset.inter_comm]

theorem place_loss {q : C22ProjectiveRoot} {X M N : Keys} {y : F}
    {A B : Signal} (v : ChannelsAt q X {y} M N A B) (b c : Bool) :
    0 < loss q (sites (place b X {y},place c M N)) := by
  cases b <;> cases c
  · apply positive_of_channels (A := A) (B := B)
    simpa [place,pack_even,pack_odd] using v
  · apply positive_of_channels (A := A) (B := -B)
    simpa [place,pack_even,pack_odd] using invert_signs v
  · apply positive_of_channels (A := B) (B := A)
    simpa [place,pack_even,pack_odd] using v.swap
  · apply positive_of_channels (A := -B) (B := A)
    simpa [place,pack_even,pack_odd] using (invert_signs v).swap

variable {q : C22ProjectiveRoot} {i : Index} {K N : Keys}

/-- A genuine complex converse on both original parities, before any
classification of which carriers satisfy Circuit. -/
theorem ordered_positive (g : Carrier i K N) (v : Circuit q K (holes i) N)
    (y : F) (b c : Bool) : ordered i y b c K N ∈ populated q := by
  obtain ⟨hx,hy⟩ := raw_first g y
  obtain ⟨hs,hn,hd⟩ := raw_second g
  have hv : Circuit q (reflectKeys y ((rawX i y K)ᶜ)) (Parity.code i) (rawN i N) := by
    rw [rawX,compl_compl,reflect_twice]
    exact raw_circuit v
  obtain ⟨A,B,w⟩ := circuit_channels hy (raw_disjoint g) (rawM_eq i N) hv
  have hu := place_stats b (rawX i y K) {y}
  have ht := place_stats c (rawM i N) (rawN i N)
  rw [hx,Finset.card_singleton] at hu
  rw [hs,Finset.disjoint_iff_inter_eq_empty.mp hd,Finset.card_empty] at ht
  obtain ⟨h₀,_,h₁⟩ := split_numbers (place b (rawX i y K) {y})
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
    ⟨mem_shape.mpr ⟨hu.1,ht.1⟩,?_,place_loss w b c⟩,hu.2.1⟩
  change majority (place b (rawX i y K) {y}) + doubles (place c (rawM i N) (rawN i N)) ≤
      (place c (rawM i N) (rawN i N)).card ∧
    doubles (place b (rawX i y K) {y}) + majority (place c (rawM i N) (rawN i N)) ≤
      (place c (rawM i N) (rawN i N)).card
  omega

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
