module

public import ButsonPowersSolution
public import BHP7PhysicalWitness
public import BHP8ExactClockSolution
public import BHP9PrintedSolution
public import BHP12NumberedSolution
import BHP7PhysicalSolution
import BHPrintedPairQuinticShare

/-! Concrete instances of the comparison theorems. -/

public section

namespace BHP7Printed.Witness
open BHP7Quadratic (product realHadamard marked)

theorem dyadicSeed :
    ∃ K : Matrix (Fin (2^1)) (Fin (2^1)) ℝ,
      realHadamard K ∧ BHP3Printed.BH (product K) 8 ∧
      IsLeast (BHP3Printed.levels (product K)) 8 ∧
      marked Complex.ofRealHom (product K) (0,0) = 27 ∧
      marked (Rat.castHom ℂ) (product K) (0,0) = 15 := by
  obtain ⟨K, hK, hb, h⟩ := physical_levels.2 1
  have actual : atMark 8 K (0,0) := ButsonDefectPowers.quadraticDirection.1 (2^1) (by decide) K hK
  refine ⟨K, hK, hb, actual.1, ?_, ?_⟩
  · exact h.2.2.1.trans (by decide)
  · exact h.2.2.2.1.trans (by decide)

end BHP7Printed.Witness

namespace BHPrintedPair.P8.ExactClock
open Filter
open scoped Real Topology

theorem firstOcticClocks :
    withClock 8 ∧ BHP3Printed.BH (attached 8 0) 8 ∧
    IsLeast (BHP3Printed.levels (attached 8 0)) 8 ∧
    ∃ r : ℕ, 0 < r ∧
      0 < fullRank Complex.ofRealHom (power r) ∧
      0 < firstRank Complex.ofRealHom (power r) (fun _ => 0) ∧
      0 < fullRank Complex.ofRealHom (attached 8 r) ∧
      0 < firstRank Complex.ofRealHom (attached 8 r) ((fun _ => 0),0) := by
  have h := full_claim
  have hc : withClock 8 := h.1.2.2 8 (by decide)
  have bh := witness_eight_height_zero.1
  have least : IsLeast (BHP3Printed.levels (attached 8 0)) 8 :=
    ButsonDefectPowers.eighthTensorPowers.2 8 (by decide) 0
  refine ⟨hc,bh,least,?_⟩
  obtain ⟨a,ha⟩ := eventually_atTop.mp h.1.2.1.1.1
  obtain ⟨i,hi⟩ := eventually_atTop.mp h.1.2.1.2.1
  obtain ⟨j,hj⟩ := eventually_atTop.mp hc.1.1
  obtain ⟨k,hk⟩ := eventually_atTop.mp hc.2.1
  let r := max 1 (max a (max i (max j k)))
  have g : max a (max i (max j k)) ≤ r := le_max_right _ _
  have ge : max i (max j k) ≤ r := (le_max_right _ _).trans g
  have g' : max j k ≤ r := (le_max_right _ _).trans ge
  exact ⟨r, lt_of_lt_of_le (by decide : 0 < 1) (le_max_left _ _),
    ha r ((le_max_left _ _).trans g),
    hi r ((le_max_left _ _).trans ge),
    hj r ((le_max_left _ _).trans g'),hk r ((le_max_right _ _).trans g')⟩

end BHPrintedPair.P8.ExactClock

namespace BHP9.Printed.Solution

theorem firstTwelfthClock :
    IsLeast (BHP3Printed.levels (BHT1TensorStatement.power (K 12) 1)) 12 :=
  (ButsonDefectPowers.twelfthRootPair.2.2.2 12 (dvd_refl 12)).2 1 (by decide)

end BHP9.Printed.Solution

namespace BHPrintedPair.Transfer.Quintic.Solution
open Butson.Quintic
open Filter
open scoped Topology

theorem positiveQuintic :
    J 1 0 = 1 ∧ J 1 1 = 0 ∧
    (∀ x : F, x ≠ 0 → x ≠ 1 → J 1 x = x) ∧
    (∀ s x : F, s ≠ 1 → J s x = x) ∧
    matrix J (1,2) (1,0) = ZMod.stdAddChar (3 : F) ∧
    matrix J (1,2) (0,0) = ZMod.stdAddChar (2 : F) ∧
    Tendsto (fun r => S J r / R J r) atTop (𝓝 (1 / 663552)) ∧
    (∀ᶠ r in atTop, 0 < R' J r (fun t => ((r : F), (t.val : F)))) ∧
    Tendsto (fun r => S' J r (fun t => ((r : F), (t.val : F))) /
      R' J r (fun t => ((r : F), (t.val : F)))) atTop (𝓝 (1 / 663552)) ∧
    Tendsto (printedGap J) atTop (𝓝 (663551 / 6635520)) := by
  obtain ⟨a, b, c, d, e, f, _, h, i, _, _⟩ := on_J
  exact ⟨a, b, c, d, e, f, ButsonDefectPowers.quinticProfile.2.2.1, h, i, quintic_positive_share.2⟩

end BHPrintedPair.Transfer.Quintic.Solution
