module

public import BHC5ClockPower
public import Mathlib.LinearAlgebra.Matrix.Trace

import BHC5ClockKernel
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

/-! Actual diagonal of the Fourier rectangle powers. The transform acts
on just the second coordinate. Tracing keeps all q^2 ordered sites. -/

noncomputable section
open Butson.FourierLetter
namespace Butson.SheetMeasure.Partial

variable {q : ℕ} [NeZero q] {ξ : ℂ}

/-- Coordinate vector supported on a single Fourier cell. -/
private def pulse (a b c d : ZMod q) : ℂ := if (c,d) = (a,b) then 1 else 0

private theorem diagonal (A : Matrix (Sites q) (Sites q) ℂ) (a b : ZMod q) :
    A.mulVec (packed (pulse a b)) (a,b) = A (a,b) (a,b) := by
  change (∑ k : Sites q, A (a,b) k * (if k = (a,b) then (1 : ℂ) else 0)) = _
  rw [Finset.sum_eq_single_of_mem (a,b) (Finset.mem_univ _)]
  · rw [ite_eq_left rfl, mul_one]
  · intro k _ ne
    rw [ite_eq_right ne, mul_zero]

private theorem read_pulse (ξ : ℂ) (a b c m : ZMod q) :
    analyze ξ (pulse a b) c m =
      if c = a then (q : ℂ)⁻¹ * tone ξ (-1 * m * b) else 0 := by
  unfold analyze transform
  rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _)]
  · by_cases h : c = a <;> simp [pulse, h]
  · intro d _ ne
    simp [pulse, ne]

private theorem term (hz : IsPrimitiveRoot ξ q) (a b t m : ZMod q) :
    tone ξ (1 * b * m) * analyze ξ (pulse a b) (a + t * m) m =
      (q : ℂ)⁻¹ * (if t * m = 0 then 1 else 0) := by
  rw [read_pulse]
  by_cases h : t * m = 0
  · rw [h, add_zero, ite_eq_left rfl, ite_eq_left rfl, mul_left_comm, ← tone_add hz,
      show 1 * b * m + -1 * m * b = 0 by ring]
    simp only [tone, ZMod.val_zero, pow_zero]
  · have ne : a + t * m ≠ a := fun e => h (add_left_cancel (e.trans (add_zero _).symm))
    rw [ite_eq_right ne, ite_eq_right h, mul_zero, mul_zero]

theorem diagonal_power (hz : IsPrimitiveRoot ξ q) (hq : (q : ℂ) ≠ 0)
    (s : ℕ) (x : Sites q) :
    (T q ξ ^ s) x x = (q : ℂ)⁻¹ * (Nat.gcd s q : ℂ) := by
  rcases x with ⟨a,b⟩
  have step := clock_act hz hq s (analyze ξ (pulse a b))
  rw [synth_analyze hz hq] at step
  calc
    _ = (T q ξ ^ s).mulVec (packed (pulse a b)) (a,b) := (diagonal _ a b).symm
    _ = packed (synth ξ (shift (s : ZMod q) (analyze ξ (pulse a b)))) (a,b) :=
      congrFun step (a,b)
    _ = (q : ℂ)⁻¹ * ∑ m : ZMod q, (if (s : ZMod q) * m = 0 then (1 : ℂ) else 0) := by
      change (∑ m : ZMod q,
        tone ξ (1 * b * m) * analyze ξ (pulse a b) (a + (s : ZMod q) * m) m) = _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun m _ => term hz _ _ _ m)
    _ = _ := by
      rw [Finset.sum_boole, ← Fintype.card_subtype, kernel_card]

theorem raw_trace (hz : IsPrimitiveRoot ξ q) (hq : (q : ℂ) ≠ 0) (s : ℕ) :
    (T q ξ ^ s).trace = (q : ℂ) * (Nat.gcd s q : ℂ) := by
  change (∑ x : Sites q, (T q ξ ^ s) x x) = _
  simp only [diagonal_power hz hq s, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Sites, Fintype.card_prod, ZMod.card, Nat.cast_mul]
  rw [mul_assoc (q : ℂ) (q : ℂ), ← mul_assoc (q : ℂ) (q : ℂ)⁻¹,
    mul_inv_cancel₀ hq, one_mul]

end Butson.SheetMeasure.Partial
end
