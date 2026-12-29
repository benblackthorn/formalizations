module

public import BHP9ScalarHit

import BHP9HexBound

public section

/- returned_no_cell supplies the hexagon bound to returned_without_cell.
   The caller need not supply a nonzero entry of MinusGate.test. -/
namespace BHP9.Packing
open Filter
open scoped Real Topology
open Butson.SheetMeasure.Physical (Balanced)
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {ζ : ℂ}

theorem returned_no_cell (H : Matrix I I ℂ) (hz : IsPrimitiveRoot ζ 12)
    (ht : ∀ i j, H i j ^ 12 = 1) (hb : Balanced H) (six : Fintype.card I = 6)
    (c₀ c₁ c₂ c₃ : ℤ)
    (tr : 1296 * (fourth H hz ht hb false).trace =
      (c₀ : ℂ) + c₁ * Scalar.root + c₂ * Scalar.root^2 + c₃ * Scalar.root^3)
    (h₂ : c₂ = 0) (h₁ : c₁ = -2*c₃)
    (bad : ¬ Scalar.IntegralChecks (c₀-30*1296) (-c₃) 3888)
    (ann : cubic (fourth H hz ht hb false) (Scalar.value (c₀-30*1296) (-c₃) 3888 : ℂ))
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
  exact returned_without_cell H hz ht hb six c₀ c₁ c₂ c₃ tr h₂ h₁ bad ann
    (BHP9.Hexagon.bound H six ht hb.flat
      (fun i k ne => (hb.rows i k).trans (ite_eq_right ne)))
    w b p im v hv read live

end BHP9.Packing
