module

public import BHT11DirectCharacters

import BHT11DirectSpikeGram
import BHT11DirectSpikeLevel
import BHT11DirectPowers

public section

namespace BHT11Direct.SpikeCheck
open BHT11Levels (Axis attainable)
open BHT11Direct.Sectors
open scoped ComplexConjugate

theorem witness {q p : ℕ} [NeZero q] [NeZero p] {ζ η : ℂ}
    (χ : Characters q p ζ η) (ρ : ZMod q →+* ZMod p) (r : ℕ) :
    BHT11Amplify.hadamard (H q p r ζ η) ∧
    (∀ i j, H q p r ζ η i j ^ q = 1) ∧
    IsLeast (attainable (H q p r ζ η)) q ∧
    (∀ i l, (∑ j, H q p r ζ η j i * conj (H q p r ζ η j l)) =
      if i = l then (Fintype.card (Axis q p r) : ℂ) else 0) :=
  ⟨balanced χ r, Ground.powers χ ρ (by rw [ZMod.natCast_self]) r, least χ ρ r, columns χ⟩

end BHT11Direct.SpikeCheck
