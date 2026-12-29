module

import RFT31CyclicFourier
public import RFT31MotionLags
import Mathlib.Algebra.GroupWithZero.Units.Basic
import RFT31IncidenceOrder

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.LaurentImages

open CyclicFibre

variable {x y z : Time → ℂ} {u : Timeˣ} {ω : ℂ}

theorem noNonzeroLagLost (r : Timeˣ) {h : Time} (hh : h ≠ 0) : (r : Time) * h ≠ 0 := by
  intro hz
  apply hh
  rw [← r.inv_mul_cancel_left h, hz, mul_zero]

theorem relabelCancel (r : Timeˣ) (z : Row) : relabel r (relabel r⁻¹ z) = z := by
  funext j
  exact congrArg z (r.inv_mul_cancel_left j)

theorem sampleZero (r : Timeˣ) (s : Time) (e : Bool) (hx : x s ≠ 0) :
    sample r s e x 0 = 1 := by
  cases e <;> simp [sample,hx]

theorem sampleUnit (r : Timeˣ) (s : Time) (e : Bool) (hx : unitRow x) :
    unitRow (sample r s e x) := by
  intro j
  have hy : ∀ k, ‖x k‖ = 1 := hx
  cases e <;> simp [sample, hy]

theorem sampleTorsion (r : Timeˣ) (s : Time) (e : Bool) (hx : ∀ j, IsOfFinOrder (x j))
    (j : Time) : IsOfFinOrder (sample r s e x j) := by
  cases e
  · exact CongruenceTorus.Indexed.quotient_order (hx _) (hx _)
  · exact CongruenceTorus.Indexed.quotient_order (hx _) (hx _)

open Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.CyclicFibre
  renaming unit_ne → unitOrigin

theorem pairedAction (r : Timeˣ) (s t : Time) (e f : Bool) (h : y ∈ mates x) :
    sample r t f y ∈ mates (sample r s e x) := by
  obtain ⟨_,hx,hy,hm⟩ := h
  refine ⟨sampleZero r t f (unitOrigin hy _), sampleUnit r s e hx, sampleUnit r t f hy, ?_⟩
  intro k hk
  rw [sampleLag _ _ _ (unitOrigin hx _), sampleLag _ _ _ (unitOrigin hy _)]
  exact hm _ (noNonzeroLagLost r hk)

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.LaurentImages
