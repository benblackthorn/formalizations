module

public import Cyc22PaleyBandSevenSinglePlacement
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

variable {q : C22ProjectiveRoot} {U V : Shore} {X M N K : Keys} {y : F}

/-- A fixed index is the unique label of the four *original* holes.
The five-row set and both disjoint sign classes are otherwise retained. -/
structure Carrier (i : Index) (K N : Keys) : Prop where
  five : K.card = 5
  nz : 0 ∉ K
  small : N.card = 2 ∨ N.card = 3
  apart : Disjoint (holes i) N

theorem chart_carrier (g : Chart U V X M N y)
    {i : Index} (hi : (M ∪ N)ᶜ = Parity.code i) :
    Carrier i (freq i (reflectKeys y (Xᶜ))) (N.image (undo i)) := by
  obtain ⟨hk,hz,_⟩ := chart_roots g
  refine ⟨(freq_card i _).trans hk,freq_nonzero i hz,?_,?_⟩
  · rw [undo_card]
    exact g.signs
  · refine Finset.disjoint_left.mpr fun t ht hn => ?_
    have h := (restore_holes i t).mp ht
    rw [← hi,Finset.mem_compl,Finset.mem_union] at h
    exact h (.inr ((undo_mem i N t).mp hn))

theorem chart_circuit (h : Circuit q K ((M ∪ N)ᶜ) N)
    {i : Index} (hi : (M ∪ N)ᶜ = Parity.code i) :
    Circuit q (freq i K) (holes i) (N.image (undo i)) := by
  unfold freq
  apply normal_circuit (h := i.1) (stepAt_ne i)
  change Circuit q K ((holes i).image (putBack i))
    ((N.image (undo i)).image (putBack i))
  rw [restore_set,← index_image,← hi]
  exact h

theorem physical_carrier (hp : (U,V) ∈ positiveSites q 7 7) (hm : majority U = 6) :
    ∃ i y b c K N, (U,V) = ordered i y b c K N ∧
      Carrier i K N ∧ Circuit q K (holes i) N := by
  obtain ⟨X,M,N,y,g,h⟩ := physical_circuit hp hm
  obtain ⟨i,hi,_⟩ := index_of_four (chart_roots g).2.2
  obtain ⟨b,c,he⟩ := ordered_chart g hi
  exact ⟨i,y,b,c,_,_,he,chart_carrier g hi,chart_circuit h hi⟩

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
