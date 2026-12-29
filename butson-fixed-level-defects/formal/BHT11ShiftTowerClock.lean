module

public import BHT11ShiftTowerDot
public import BHT11FifthFibres

import Mathlib.Algebra.BigOperators.Ring.Finset

public section

noncomputable section
namespace Butson.ShiftChart.Tower

variable {ℓ : ℕ} [Fact ℓ.Prime]
open Butson.PrimeClock Butson.FourierLetter

variable {r : ℕ} {ξ : ℂ}

/-- Contribution of the added Fourier factors to the twisted rectangle phase. -/
@[expose] def tailPhase (ξ : ℂ) (u : (ZMod ℓ)ˣ) (U Y C B : WAt ℓ r) : ℂ :=
  tone ξ (u.val * dot (U-C) (B-Y))

/-- Character of the two added words at the chosen pair of frequencies. -/
@[expose] def tailMode (ξ : ℂ) (α β U Y : WAt ℓ r) : ℂ :=
  tone ξ (dot α U + dot β Y)

private theorem tail_cut (u : (ZMod ℓ)ˣ) (β C U : WAt ℓ r) :
    β = u.val • (C-U) ↔ C = U + u.inv • β := by
  constructor
  · intro e
    rw [e, smul_smul, u.inv_val, one_smul, add_comm U, sub_add_cancel]
  · intro e
    rw [e, add_sub_cancel_left, smul_smul, u.val_inv, one_smul]

private theorem tail_inner (hz : IsPrimitiveRoot ξ ℓ) (u : (ZMod ℓ)ˣ) (α β U Y C : WAt ℓ r) :
    (∑ B, tailPhase ξ u U Y C B * tailMode ξ α β C B) =
    (if C = U + u.inv • β then (ℓ:ℂ)^r else 0) *
      tone ξ (dot (u.val • (C-U)) Y + dot α C) := by
  have hs : (∑ B : WAt ℓ r, wave ξ (β - u.val • (C-U)) B) =
      if β = u.val • (C-U) then (ℓ:ℂ)^r else 0 := by
    simpa using select_sum hz β (u.val • (C-U))
  simp only [← tail_cut u β C U]
  rw [← hs, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro B _
  unfold tailPhase tailMode
  rw [wave_dot hz, ← tone_add hz, ← tone_add hz]
  apply congrArg (tone ξ)
  simp only [dot_right, dot_sub, dot_scale]
  ring

/-- The two Word slots are simultaneous, and the signed label is −α·β.
    This is the unnormalised tail sum, including the singleton r=0 tail. -/
theorem tail_sum (hz : IsPrimitiveRoot ξ ℓ) (u : (ZMod ℓ)ˣ) (α β U Y : WAt ℓ r) :
    (∑ C, ∑ B, tailPhase ξ u U Y C B * tailMode ξ α β C B) =
      (ℓ:ℂ)^r * (tone ξ (-(FifthCount.label α β * u.inv)) * tailMode ξ α β U Y) := by
  simp only [tail_inner hz, ite_mul, zero_mul]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [add_sub_cancel_left, smul_smul, u.val_inv, one_smul]
  unfold tailMode
  rw [← tone_add hz]
  apply congrArg ((ℓ:ℂ)^r * ·)
  apply congrArg (tone ξ)
  rw [dot_add, dot_flip α (u.inv • β), dot_scale, dot_flip β α]
  change _ = -(-dot α β * u.inv) + _
  ring

end Butson.ShiftChart.Tower
end
