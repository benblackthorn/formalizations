module

public import BHP9CubicJoint
public import BHP9ClockPhysical
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import BHP9QuarterPhysical
import BHP9ClockTransfer
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.Order.Basic

public section

/- All test data are finite. The full power clocks use one F_q inside
   each copy, with the same global unit on every coordinate. -/
noncomputable section
namespace BHP9.Packing
open Filter
open scoped Real Topology
open Butson.SheetMeasure.Physical (Balanced)
open Butson.TensorScale.Literal.Bridge (letters)

private theorem lower_of_leading (E : ℕ → ℕ)
    (h : Tendsto (fun r : ℕ => Real.sqrt (r : ℝ) * ((E r : ℝ) / 36^r))
      atTop (𝓝 (Real.sqrt 3 / (4 * Real.sqrt π)))) : Clock.Lower E := by
  let c := Real.sqrt 3 / (4 * Real.sqrt π)
  have p := Real.pi_pos
  have hc : 0 < c := by unfold c; positivity
  have t := (tendsto_order.mp h).1 (c/2) (show c/2 < c by linarith)
  refine ⟨c/2,by positivity,t.mono ?_⟩
  intro r hr
  change c/2 < Real.sqrt (r : ℝ) * ((E r : ℝ) / 36^r) at hr
  rw [← mul_div_assoc,lt_div_iff₀ (by positivity : (0 : ℝ) < 36^r)] at hr
  exact hr.le

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {ζ : ℂ}

theorem criterion (H : Matrix I I ℂ) (hz : IsPrimitiveRoot ζ 12)
    (ht : ∀ i j, H i j ^ 12 = 1) (hb : Balanced H) (six : Fintype.card I = 6)
    (t : Bool → ℝ) (S : ∀ j, Spectral (fourth H hz ht hb j) (t j))
    (C : ((letters 12 H 1)^2 + 1).det = 0)
    (w : Fin 15 → List (ZMod 12)ˣ) (b : Fin 15 → Bool)
    (p : Fin 15 → (I × I) × (I × I)) (im : Fin 15 → Bool)
    (Q : Matrix (Fin 15) (Fin 15) ℝ)
    (M : sample (rays H hz ht hb w b) p im * Q = 1) :
    (∀ r : ℕ, Fintype.card (Fin r → I) = 6^r) ∧
    Tendsto (fun r : ℕ => Real.sqrt (r : ℝ) * ((Clock.realDim H r : ℝ) / 36^r))
      atTop (𝓝 (Real.sqrt 3 / (4 * Real.sqrt π))) ∧
    Clock.Upper (Clock.jointDim H) ∧
    ∀ a : ∀ r, Fin r → I, Clock.Bound H a ∧
      ∀ (q : ℕ) [NeZero q] (η : ℂ), 12 ∣ q → IsPrimitiveRoot η q →
        (∀ r : ℕ, Fintype.card (Fin r → I × ZMod q) = (6*q)^r) ∧
        ∀ d : ∀ r, Fin r → I × ZMod q, Clock.Bound (Clock.inflate q H η) d := by
  have real := real_of_SC H hz ht hb six (t false) (S false) C
  have lo := lower_of_leading _ real
  have hi := joint_of_SM H hz ht hb six t S w b p im Q M
  refine ⟨?_,real,hi,?_⟩
  · intro r
    rw [Fintype.card_fun,Fintype.card_fin,six]
  · intro a
    refine ⟨(Clock.transfer six hb ht (dvd_refl 12) hz lo hi a
      (fun r i => (a r i,0))).2.1,?_⟩
    intro q qpos η divides root
    exact ⟨(Clock.transfer six hb ht divides root lo hi a (fun r i => (a r i,0))).1,
      fun d => (Clock.transfer six hb ht divides root lo hi a d).2.2⟩

end BHP9.Packing
end
