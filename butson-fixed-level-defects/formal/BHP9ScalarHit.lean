module

public import BHP9ReturnedCriterion

import BHP9PhysicalMinus
import Mathlib.Analysis.Real.Sqrt
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

public section

/- scalar_hit uses the trace of the fourth power for the original matrix.
   returned_without_cell uses this hit to apply returned_criterion. -/
namespace BHP9.Packing
open Filter
open scoped Real Topology
open Butson.SheetMeasure.Physical (Balanced)
open Butson.TensorScale.Literal.Bridge (letters)
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {ζ : ℂ}
open scoped ComplexConjugate

open BHP9.Packing.Scalar renaming cube → scalar_root_cube

/- Isolated conversion probe.  The subgoal after congrArg is the finite
   station-false label versus 1, not equality of unknown complex arrays. -/
private theorem original_station (H : Matrix I I ℂ) (hz : IsPrimitiveRoot ζ 12)
    (ht : ∀ i j, H i j ^ 12 = 1) (hb : Balanced H) :
    fourth H hz ht hb false = (letters 12 H 1)^4 := by
  rw [Fifth.ordered_fourth H hz ht hb false]
  refine congrArg (fun u : (ZMod 12)ˣ => (letters 12 H u)^4) ?_
  decide

theorem scalar_hit (H : Matrix I I ℂ) (hz : IsPrimitiveRoot ζ 12)
    (ht : ∀ i j, H i j ^ 12 = 1) (hb : Balanced H) (six : Fintype.card I = 6)
    (c₀ c₁ c₂ c₃ : ℤ)
    (tr : 1296 * (fourth H hz ht hb false).trace =
      (c₀ : ℂ) + c₁ * Scalar.root + c₂ * Scalar.root^2 + c₃ * Scalar.root^3)
    (h₂ : c₂ = 0) (h₁ : c₁ = -2*c₃)
    (bad : ¬ Scalar.IntegralChecks (c₀-30*1296) (-c₃) 3888)
    (bound : (∑ i : I, ∑ k : I,
      Complex.normSq (∑ j : I, (H i j * conj (H k j))^2)) ≤ 816) :
    ∃ i j : I × I,
      MinusGate.test (letters 12 H 1) (Scalar.value (c₀-30*1296) (-c₃) 3888) i j ≠ 0 := by
  have ne : Scalar.value (c₀-30*1296) (-c₃) 3888 ≠ 2 := by
    intro h
    apply bad
    refine Scalar.necessary hz (c₀-30*1296) (-c₃) 3888 (by decide) ?_
    rw [h, Complex.ofReal_ofNat]
    have e : IsIntegral ℤ (algebraMap ℤ ℂ (2:ℤ)) := isIntegral_algebraMap
    simpa using e
  refine AutomaticMinus.first_hit H six hb _ ne ?_ bound
  rw [original_station H hz ht hb] at tr
  apply mul_left_cancel₀ (show (1296:ℂ) ≠ 0 by norm_num)
  rw [tr, h₂, h₁, scalar_root_cube]
  unfold Scalar.value Scalar.root Scalar.radical
  push_cast
  ring

theorem returned_without_cell (H : Matrix I I ℂ) (hz : IsPrimitiveRoot ζ 12)
    (ht : ∀ i j, H i j ^ 12 = 1) (hb : Balanced H) (six : Fintype.card I = 6)
    (c₀ c₁ c₂ c₃ : ℤ)
    (tr : 1296 * (fourth H hz ht hb false).trace =
      (c₀ : ℂ) + c₁ * Scalar.root + c₂ * Scalar.root^2 + c₃ * Scalar.root^3)
    (h₂ : c₂ = 0) (h₁ : c₁ = -2*c₃)
    (bad : ¬ Scalar.IntegralChecks (c₀-30*1296) (-c₃) 3888)
    (ann : cubic (fourth H hz ht hb false) (Scalar.value (c₀-30*1296) (-c₃) 3888 : ℂ))
    (bound : (∑ i : I, ∑ k : I,
      Complex.normSq (∑ j : I, (H i j * conj (H k j))^2)) ≤ 816)
    (w : Fin 15 → List (ZMod 12)ˣ) (b : Fin 15 → Bool)
    (p : Fin 15 → (I × I) × (I × I)) (im : Fin 15 → Bool)
    (v : Place13.Grid (Fin 15)) (hv : Place13.Valid v)
    (read : Place13.Reads v (sample (rays H hz ht hb w b) p im))
    (live : (Place13.residue v).det ≠ 0) :
    (∀ r : ℕ, Fintype.card (Fin r → I) = 6^r) ∧
    Tendsto (fun r : ℕ => Real.sqrt (r : ℝ) * ((Clock.realDim H r : ℝ) / 36^r))
      atTop (𝓝 (Real.sqrt 3 / (4 * Real.sqrt π))) ∧
    Clock.Upper (Clock.jointDim H) ∧
    ∀ a : ∀ r, Fin r → I, Clock.Bound H a ∧
      ∀ (q : ℕ) [NeZero q] (η : ℂ), 12 ∣ q → IsPrimitiveRoot η q →
        (∀ r : ℕ, Fintype.card (Fin r → I × ZMod q) = (6*q)^r) ∧
        ∀ d : ∀ r, Fin r → I × ZMod q, Clock.Bound (Clock.inflate q H η) d := by
  obtain ⟨i, j, h⟩ := scalar_hit H hz ht hb six c₀ c₁ c₂ c₃ tr h₂ h₁ bad bound
  exact returned_criterion H hz ht hb six c₀ c₁ c₂ c₃ tr h₂ h₁ bad ann
    i j h w b p im v hv read live

end BHP9.Packing
