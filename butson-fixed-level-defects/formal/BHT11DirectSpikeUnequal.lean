module

public import BHT11LevelsStatement
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import BHT11DirectSpikeOrdered
import BHT11DirectSpikeMiss

public section

namespace BHT11Direct.SpikeCheck
open BHT11Levels (Axis exceptional equalAt)
open BHT11Amplify (gap)

theorem not_equal {q : ℕ} [NeZero q] [Fintype ((ZMod q)ˣ)] {ζ : ℂ}
    (h : ¬ exceptional q) (hz : IsPrimitiveRoot ζ q) : ¬ equalAt q := by
  obtain ⟨v⟩ := miss h
  have gt := large h
  have hq : 2 < q := lt_trans (by decide : 2 < 4) gt
  have spec := ordered hq hz hz (RingHom.id (ZMod q)) v
  obtain ⟨size, gram, powers, _, _, lo, _⟩ := spec.2 0
  intro hEq
  have same := hEq (Axis q q 0) (H q q 0 ζ ζ) powers gram
  have bad : gap (H q q 0 ζ ζ) = 0 := by
    unfold gap
    rw [same, Nat.sub_self]
  change Fintype.card (Axis q q 0) = q^2 * q^0 at size
  change (Fintype.card (Axis q q 0))^2 ≤ q^4 * gap (H q q 0 ζ ζ) at lo
  rw [size, pow_zero, mul_one, bad, mul_zero] at lo
  have z : (q^2)^2 = 0 := Nat.le_antisymm lo (Nat.zero_le _)
  exact (pow_ne_zero 2 (pow_ne_zero 2 (NeZero.ne q))) z

end BHT11Direct.SpikeCheck
