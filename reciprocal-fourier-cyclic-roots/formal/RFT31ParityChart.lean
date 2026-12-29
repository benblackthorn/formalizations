module

import RFT31RigidSigns
public import RFT31ParitySplit
public import RFT31GraphFourier
public import Mathlib.Algebra.Ring.Commute

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.T39Parity

open BoundaryFibre NinthRoster NinthRoster.CyclicFibre Twin

variable {A B : Time → Time → ℂ} {x : Time → ℂ} {w : Time → ℂ}
  {d b c : Bool} {ω : ℂ} {q : Slots Time}

open Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.RigidTrace renaming half_root → minusOne

theorem signPow (k : Time) : (-1 : ℂ)^k.val = sign (parity k) := by
  rw [neg_one_pow_eq_pow_mod_two]
  have he : k.val % 2 = 0 ∨ k.val % 2 = 1 := by omega
  rcases he with h|h <;> simp [sign,RF.T41.Fourteen.Newton.JZero.spin,parity,h]

theorem forwardSign (hω : IsPrimitiveRoot ω 26) (k : Time) :
    forward ω k 13 = sign (parity k) := by
  change (ω ^ k.val) ^ 13 = _
  rw [CongruenceTorus.pow_flip,minusOne hω,signPow]

theorem forwardChart (hω : IsPrimitiveRoot ω 26) : chart (forward ω) := by
  constructor
  · intro k j
    exact (CongruenceTorus.character_add hω k j 13).trans
      (show forward ω k j * forward ω k 13 = _ by rw [forwardSign hω,mul_comm])
  · intro k j
    exact pow_ne_zero _ (pow_ne_zero _ (hω.ne_zero (by decide)))

theorem backwardChart (hω : IsPrimitiveRoot ω 26) : chart (backward ω) := by
  obtain ⟨hu,hn⟩ := forwardChart hω
  constructor
  · intro k j
    rw [backward,hu,map_mul,backward]
    have he : (starRingEnd ℂ) (sign (parity k)) = sign (parity k) := by
      cases parity k <;> simp [sign,RF.T41.Fourteen.Newton.JZero.spin]
    rw [he]
  · intro k j
    exact (map_ne_zero (starRingEnd ℂ)).mpr (hn k j)

end Legendre.Kary.Signed.Laurent.FourierNewton.T39Parity
