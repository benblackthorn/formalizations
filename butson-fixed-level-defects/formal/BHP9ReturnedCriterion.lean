module

public import BHP9ScalarCheck
public import BHP9MinusGate
public import BHP9ReturnedPlace
public import BHP9ClockPhysical

import BHP9Criterion

public section

/- Direct consumer of the returned checks; no separate station-five or rank input. -/
namespace BHP9.Packing
open Filter
open scoped Real Topology
open Butson.SheetMeasure.Physical (Balanced)
open Butson.TensorScale.Literal.Bridge (letters)

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {ζ : ℂ}

theorem returned_criterion (H : Matrix I I ℂ) (hz : IsPrimitiveRoot ζ 12)
    (ht : ∀ i j, H i j ^ 12 = 1) (hb : Balanced H) (six : Fintype.card I = 6)
    (c₀ c₁ c₂ c₃ : ℤ)
    (tr : 1296 * (fourth H hz ht hb false).trace =
      (c₀ : ℂ) + c₁ * Scalar.root + c₂ * Scalar.root^2 + c₃ * Scalar.root^3)
    (h₂ : c₂ = 0) (h₁ : c₁ = -2*c₃)
    (bad : ¬ Scalar.IntegralChecks (c₀-30*1296) (-c₃) 3888)
    (ann : cubic (fourth H hz ht hb false) (Scalar.value (c₀-30*1296) (-c₃) 3888 : ℂ))
    (i j : I × I)
    (hit : MinusGate.test (letters 12 H 1) (Scalar.value (c₀-30*1296) (-c₃) 3888) i j ≠ 0)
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
  have s := Scalar.first H hz ht hb c₀ c₁ c₂ c₃ tr h₂ h₁ bad ann
  obtain ⟨τ, h₀, S⟩ := Fifth.both H hz ht hb s
  have hit₀ : MinusGate.test (letters 12 H 1) (τ false) i j ≠ 0 := by
    rw [h₀]
    exact hit
  have C := (MinusGate.ordered H hz ht hb (S false)).mpr
    ((MinusGate.nonzero_iff (MinusGate.test (letters 12 H 1) (τ false))).mpr ⟨i, j, hit₀⟩)
  obtain ⟨Q, M⟩ := Place13.returned H hz ht hb w b p im v hv read live
  exact criterion H hz ht hb six τ S C w b p im Q M

end BHP9.Packing
