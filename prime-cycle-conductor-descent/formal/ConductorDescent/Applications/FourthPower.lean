module

public import ConductorDescent.Statements.CyclicPairs
import ConductorDescent.Applications.FiveAngles
import ConductorDescent.Applications.PowerLabels
import ConductorDescent.Applications.HighPowers
import ConductorDescent.Applications.StablePowers

/-!
# Twenty-nine through the fourth power of five

The diagonal cut makes the simultaneous multiplier strictly
smaller than 625. A single lowering step thus brings 3125 into
range of the fourth power test.
-/

public section

namespace ConductorDescent

theorem fourth_power_suffices
    (h : normalizedPairs 625 (CyclicTime 29) ⊆ normalizedPairs 25 (CyclicTime 29))
    {a : ℕ} (ha : 2 ≤ a) :
    normalizedPairs (5 ^ a) (CyclicTime 29) = normalizedPairs 25 (CyclicTime 29) := by
  refine stable_powers (r := 6) (b := 2) (by decide) (by decide : 2 + 1 ≤ 5)
    (by decide) ?_ ha
  rintro ⟨A, B⟩ hw
  have hp := split_of_normalized (r := 6) (n := 4) (by simp [CyclicTime]) hw
  have hu := powers_of_labels (m := 5 ^ 4) hw.1.1 hw.1.2.1
  obtain ⟨d, hd, hl, f, he⟩ := hp.five_angles hu
  have ht := lower_by_tilt (n := 2) (by decide : 2 + 1 ≤ 4) h hp
    (joint_alphabet.mpr ⟨hw.1.1, hw.1.2.1⟩) he.compatible.rows hd (hl.trans_lt (by decide))
  obtain ⟨hx, hy⟩ := joint_alphabet.mp ht
  exact h (hp.normalized hx hy)

end ConductorDescent
