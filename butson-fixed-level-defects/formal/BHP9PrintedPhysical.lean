module

public import BHP9PrintedArray
public import BHP9ClockBounds
public import BHP9ClockGauge
public import BHP9ClockPhysical
public import Mathlib.Data.Fintype.Pi
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import BHP9PrintedResidual
import BHP9PrintedRates
import BHP9PrintedWords
import BHP9FreshGram
import BHP9FreshOriginProjection
import BHP9FreshRayRates

public section

namespace BHP9.Printed

open Filter
open scoped Real Topology

theorem physical :
    (∀ r : ℕ, Fintype.card (Fin r → Site) = 6^r) ∧
    Tendsto (fun r : ℕ => Real.sqrt (r : ℝ) * ((Clock.realDim H r : ℝ) / 36^r))
      atTop (𝓝 (Real.sqrt 3 / (4 * Real.sqrt π))) ∧
    Clock.Upper (Clock.jointDim H) ∧
    ∀ a : ∀ r, Fin r → Site, Clock.Bound H a ∧
      ∀ (q : ℕ) [NeZero q] (η : ℂ), 12 ∣ q → IsPrimitiveRoot η q →
        (∀ r : ℕ, Fintype.card (Fin r → Site × ZMod q) = (6*q)^r) ∧
        ∀ d : ∀ r, Fin r → Site × ZMod q, Clock.Bound (Clock.inflate q H η) d := by
  obtain ⟨size,scale,upper,uniform⟩ :=
    Fresh.rates_of_cells Fresh.Scan.Gate.PhysicalOrigin.cells
  refine ⟨size, ?_, ?_, ?_⟩
  · rw [original.real_eq]
    exact scale
  · rw [original.joint_eq]
    exact upper
  · intro a
    have base := uniform a
    refine ⟨original.bound Fresh.balanced a a base.1, ?_⟩
    intro q nq η hq he
    obtain ⟨count,all⟩ := base.2 q η hq he
    refine ⟨count, ?_⟩
    intro d
    exact (original.withClock q η).bound
      (Clock.inflated_gram he Fresh.balanced) d d (all d)

end BHP9.Printed
