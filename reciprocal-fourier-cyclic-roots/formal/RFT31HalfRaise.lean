module

import RFT31CircleOrder
public import RFT31HalfLift

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.HalfGuard

open CongruenceTorus AnchorSlot

variable {u t ω : ℂ} {i : Fin 29} {b : Bool} {p m r : ℕ}

variable {N a d : ℕ} {S : Finset Label}

theorem one_batch (p : ℕ) (u t : ℂ) :
    batch p u (fun _ => t) 1 = lag (shore p u t) := by
  funext j
  simp [batch]

theorem powers (hn : 0 < N) (hn' : 78 ∣ N) (hu : IsPrimitiveRoot u 3)
    (hw : IsPrimitiveRoot ω 26) (ht : t^N = 1) (ha : a.Coprime N)
    (hc : a % 78 = 1) (he : subtotal S p u ω t = 26 * (r : ℂ)) :
    subtotal S p u ω (t^a) = 26 * (r : ℂ) := by
  have hu' := enlarged hu.pow_eq_one (by decide : 3 ∣ 78)
  have hw' := enlarged hw.pow_eq_one (by decide : 26 ∣ 78)
  have yu : u^a = u := by rw [← periodic hu', hc, pow_one]
  have yw : ω^a = ω := by rw [← periodic hw', hc, pow_one]
  have h := fixed_batch (S := S) (p := p) (v := fun _ => t) (d := 1) (r := r)
    hn (enlarged hu' hn') (enlarged hw' hn') (fun _ => ht) ha
    (by rw [one_batch, Nat.cast_one, mul_one]; exact he)
  rw [yu, yw, one_batch, Nat.cast_one, mul_one] at h
  exact h

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.HalfGuard
