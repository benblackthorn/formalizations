module

public import BHC5PartialFourier

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

/-! On columns synthesized from arbitrary w(a,m), the sign
+u(a−c)(d−b) selects c=a+u⁻¹m. There is no restriction on the
other frequency, no factorwise choice of units and no prime q. -/

noncomputable section
open Butson.FourierLetter
namespace Butson.SheetMeasure.Partial

variable {q : ℕ} [NeZero q] {K : Type*} [Field K]

/-- Shear the first index by `t` times the frequency in the second index. -/
@[expose] def shift (t : ZMod q) (w : ZMod q → ZMod q → K) (a m : ZMod q) :=
  w (a + t * m) m

private theorem kernel {ξ : K} (hz : IsPrimitiveRoot ξ q) (r m b : ZMod q) :
    (∑ d : ZMod q, tone ξ (r * (d - b)) * tone ξ (d * m)) =
      if r + m = 0 then (q : K) * tone ξ (b * m) else 0 := by
  calc
    _ = (∑ d : ZMod q, tone ξ ((r + m) * d)) * tone ξ (-(r * b)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro d _
      rw [← tone_add hz, ← tone_add hz]
      apply congrArg (tone (q := q) ξ)
      ring
    _ = _ := by
      rw [tone_sum hz]
      by_cases e : r + m = 0
      · have h : -(r * b) = b * m := by
          calc
            _ = b * m - (r + m) * b := by ring
            _ = _ := by rw [e, zero_mul, sub_zero]
        simp only [ite_eq_left e, h]
      · simp only [ite_eq_right e, zero_mul]

omit [NeZero q] in
private theorem selects (u : (ZMod q)ˣ) (a c m : ZMod q) :
    (u : ZMod q) * (a - c) + m = 0 ↔ c = a + (↑(u⁻¹) : ZMod q) * m := by
  constructor
  · intro e
    have h := congrArg (fun x : ZMod q => (↑(u⁻¹) : ZMod q) * x) e
    change (↑(u⁻¹) : ZMod q) * ((u : ZMod q) * (a - c) + m) =
      (↑(u⁻¹) : ZMod q) * 0 at h
    rw [mul_add, ← mul_assoc, Units.inv_mul, one_mul, mul_zero] at h
    apply Eq.symm
    apply sub_eq_zero.mp
    exact (show a + (↑(u⁻¹) : ZMod q) * m - c =
      a - c + (↑(u⁻¹) : ZMod q) * m by ring).trans h
  · intro e
    rw [e, show a - (a + (↑(u⁻¹) : ZMod q) * m) =
      -((↑(u⁻¹) : ZMod q) * m) by ring, mul_neg, ← mul_assoc,
      Units.mul_inv, one_mul, neg_add_cancel]

theorem shifted {ξ : K} (hz : IsPrimitiveRoot ξ q) (hq : (q : K) ≠ 0)
    (u : (ZMod q)ˣ) (w : ZMod q → ZMod q → K) :
    letter ξ u (synth ξ w) = synth ξ (shift (↑(u⁻¹) : ZMod q) w) := by
  funext a b
  let W (c m : ZMod q) := if (u : ZMod q) * (a - c) + m = 0 then
    (q : K) * tone ξ (b * m) else 0
  have block (c : ZMod q) :
      (∑ d : ZMod q, tone ξ ((u : ZMod q) * (a - c) * (d - b)) * synth ξ w c d) =
        ∑ m : ZMod q, W c m * w c m := by
    simp only [synth, transform, one_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro m _
    dsimp only [W]
    rw [← kernel hz, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun d _ => (mul_assoc _ _ _).symm)
  have line (m : ZMod q) : (∑ c : ZMod q, W c m * w c m) =
      (q : K) * (tone ξ (b * m) * shift (↑(u⁻¹) : ZMod q) w a m) := by
    let z := a + (↑(u⁻¹) : ZMod q) * m
    rw [Finset.sum_eq_single_of_mem z (Finset.mem_univ _)]
    · dsimp only [W, z, shift]
      rw [ite_eq_left ((selects u a (a + (↑(u⁻¹) : ZMod q) * m) m).mpr rfl), mul_assoc]
    · intro c _ ne
      dsimp only [W]
      rw [ite_eq_right (mt (selects u a c m).mp ne), zero_mul]
  unfold letter
  simp only [block]
  rw [Finset.sum_comm]
  simp only [line, ← Finset.mul_sum]
  rw [← mul_assoc, inv_mul_cancel₀ hq, one_mul]
  simp only [synth, transform, one_mul]

end Butson.SheetMeasure.Partial
end
