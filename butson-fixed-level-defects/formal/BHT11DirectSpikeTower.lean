module

public import BHT11DirectSpike
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import BHT11DirectSpikeOrdered
import BHT11DirectSpikeMiss

public section

namespace BHT11Direct.SpikeCheck
open BHT11Levels (Axis exceptional)
open BHT11Amplify (gap)

theorem literal_witness {q p : ℕ} [NeZero q] [NeZero p] [Fintype ((ZMod q)ˣ)]
    {ζ η : ℂ} (h : ¬ exceptional q)
    (M : Fintype.card ((ZMod q)ˣ) = Nat.totient q)
    (hz : IsPrimitiveRoot ζ q) (he : IsPrimitiveRoot η p)
    (ρ : ZMod q →+* ZMod p) :
    BHT11Levels.witness q p (q^4) 0 (fun r => H q p r ζ η) := by
  obtain ⟨v⟩ := miss h
  have gt := large h
  have spec := ordered (lt_trans (by decide : 2 < 4) gt) hz he ρ v
  refine ⟨?_, ?_⟩
  · rw [← M]
    exact spec.1
  · intro r
    obtain ⟨size, gram, powers, leastQ, _, lo, hi⟩ := spec.2 r
    refine ⟨size, powers, gram, leastQ, ?_⟩
    intro _
    change Fintype.card (Axis q p r) = q^2 * p^r at size
    change (q^2 * p^r)^2 ≤ q^4 * gap (H q p r ζ η) ∧
      gap (H q p r ζ η) ≤ q^4 * (q^2 * p^r)^2
    rw [← size]
    exact ⟨lo, hi⟩

end BHT11Direct.SpikeCheck
