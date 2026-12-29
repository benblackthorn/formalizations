module

public import Cyc22PaleyBandSevenSingleOriginal
import Mathlib.Data.Finset.BooleanAlgebra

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

/-- Complement of the reflected original frequency keys. -/
@[expose] def rawX (i : Index) (y : F) (K : Keys) :=
  (reflectKeys y (rawK i K))ᶜ

/-- Parity placement of the two key sets in either order. -/
@[expose] def place (b : Bool) (M N : Keys) :=
  if b then pack N M else pack M N

/-- Both parity placements survive normalization. In particular the
column sign is not forced by the parity choice on the rows. -/
@[expose] def ordered (i : Index) (y : F) (b c : Bool) (K N : Keys) : Masks :=
  (place b (rawX i y K) {y},place c (rawM i N) (rawN i N))

theorem place_of_keys {U : Shore} {S T : Keys}
    (h : (keys U 0 = S ∧ keys U 1 = T) ∨ (keys U 1 = S ∧ keys U 0 = T)) :
    ∃ b, U = place b S T := by
  rcases h with ⟨hs,ht⟩|⟨hs,ht⟩
  · refine ⟨false,?_⟩
    change U = pack S T
    rw [← hs,← ht,pack_keys]
  · refine ⟨true,?_⟩
    change U = pack T S
    rw [← hs,← ht,pack_keys]

theorem ordered_chart {U V : Shore} {X M N : Keys} {y : F} (g : Chart U V X M N y)
    {i : Index} (hi : (M ∪ N)ᶜ = Parity.code i) :
    ∃ b c, (U,V) =
      ordered i y b c (freq i (reflectKeys y (Xᶜ))) (N.image (undo i)) := by
  obtain ⟨b,hb⟩ := place_of_keys g.rows
  obtain ⟨c,hc⟩ := place_of_keys g.columns
  refine ⟨b,c,?_⟩
  rw [ordered,rawX,raw_freq,reflect_twice,compl_compl,large_restored g.separate hi,
    rawN,restore_set,← hb,← hc]

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
