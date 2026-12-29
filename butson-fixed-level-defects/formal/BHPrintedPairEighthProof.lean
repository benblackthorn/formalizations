module

public import BHPrintedPairStatements

import BHP8EighthTerminal

public section

namespace BHPrintedPair.P8

theorem eighth_root_tower :
    eighthRootTower ∧
      ∀ r : ℕ, attached 8 r ((fun _ => 0), 1) ((fun _ => 0), 1) = positive 8 := by
  have good : eighthRootTower := by
    obtain ⟨ordinary, clocks⟩ := BHP8Eighth.eighth_root_tower
    obtain ⟨a, b, c, d⟩ := ordinary
    refine ⟨?_, ?_, ?_⟩
    · unfold bareDefects
      exact ⟨a, b⟩
    · unfold bareShares
      exact ⟨BHP8.Peak.share_readback c, BHP8.Peak.share_readback d⟩
    · intro q hq h
      unfold withClock
      exact ⟨BHP8.Peak.share_readback (clocks q h),
        BHP8.Peak.share_readback (BHP8Eighth.marked_clock h)⟩
  refine ⟨good, ?_⟩
  intro r
  have h0 : base 0 0 = 1 := pow_zero (positive 8)
  change power r (fun _ => 0) (fun _ => 0) * positive 8 ^ ((1 : ZMod 8)*1).val = _
  rw [show ((1 : ZMod 8)*1).val = 1 by decide, pow_one]
  simp [power, h0]

end BHPrintedPair.P8
