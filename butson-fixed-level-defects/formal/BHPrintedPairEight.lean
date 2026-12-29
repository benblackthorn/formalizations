module

public import BHPrintedPairStatements

import BHPrintedPairEighthProof
import BHPrintedPairEighthConformance

public section

namespace BHPrintedPair.P8
open Filter
open scoped Topology Real

/-- The clock is present once, even at the empty word. At a common positive
    height the bare marked, clocked full and clocked marked denominators are positive. -/
theorem eight_instance :
    withClock 8 ∧
    (∀ r : ℕ, attached 8 r ((fun _ => 0), 1) ((fun _ => 0), 1) = positive 8) ∧
    ∃ r : ℕ, 0 < r ∧
      0 < firstRank Complex.ofRealHom (power r) (fun _ => 0) ∧
      0 < fullRank Complex.ofRealHom (attached 8 r) ∧
      0 < firstRank Complex.ofRealHom (attached 8 r) ((fun _ => 0), 0) := by
  have checked := BHPrintedPair.P8.Solution.answer
  have hc : withClock 8 := checked.2.2 8 (by decide)
  refine ⟨hc, eighth_root_tower.2, ?_⟩
  obtain ⟨i, hi⟩ := eventually_atTop.mp checked.2.1.2.1
  obtain ⟨j, hj⟩ := eventually_atTop.mp hc.1.1
  obtain ⟨k, hk⟩ := eventually_atTop.mp hc.2.1
  let r := max 1 (max i (max j k))
  have h : max i (max j k) ≤ r := le_max_right _ _
  have h' : max j k ≤ r := (le_max_right _ _).trans h
  exact ⟨r, lt_of_lt_of_le (by decide : 0 < 1) (le_max_left _ _),
    hi r ((le_max_left _ _).trans h),
    hj r ((le_max_left _ _).trans h'), hk r ((le_max_right _ _).trans h')⟩

end BHPrintedPair.P8
