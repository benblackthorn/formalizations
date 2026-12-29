module

public import BHT11LevelsStatement
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import BHT11DirectSpikeUnequal
import BHT11DirectSpikeDivisor
import BHT11DirectExceptional

public section

namespace BHT11Direct.SpikeCheck

theorem earlier_of {q : ℕ} [NeZero q] [Fintype ((ZMod q)ˣ)] {ζ : ℂ}
    (M : Fintype.card ((ZMod q)ˣ) = Nat.totient q)
    (hz : IsPrimitiveRoot ζ q) : BHT11Levels.earlier q := by
  unfold BHT11Levels.earlier
  refine ⟨⟨?_, BHT11Direct.Small.alphabet⟩, ?_⟩
  · intro same
    exact Classical.byContradiction (fun h => not_equal h hz same)
  · intro h
    refine ⟨q^4, 0, Nat.pos_of_ne_zero (pow_ne_zero 4 (NeZero.ne q)), ?_⟩
    intro p pp pd
    let : NeZero p := ⟨pp.ne_zero⟩
    obtain ⟨m, e⟩ := pd
    exact ⟨fun r => H q p r ζ (ζ^m), divisor_witness h M hz e⟩

end BHT11Direct.SpikeCheck
