module

public import RFT31HalfAnchor

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.HalfGuard

open CongruenceTorus AnchorSlot

variable {S : Finset Label} {u ω t c : ℂ} {r d p : ℕ}
variable {v : ℕ → ℂ} {x : Label → ℂ} {k h : Label}

theorem linear_batch (ω : ℂ) (p : ℕ) (u : ℂ) (v : ℕ → ℂ) (d : ℕ) (k : Label) :
    transform ω (batch p u v d) k =
      ∑ j ∈ Finset.range d, profile ω (shore p u (v j)) k := by
  simp only [batch, profile, transform, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem obs_batch (ω : ℂ) (p : ℕ) (u : ℂ) (v : ℕ → ℂ) (d : ℕ) (S : Finset Label) :
    obs ω S (batch p u v d) =
      ∑ j ∈ Finset.range d, subtotal S p u ω (v j) := by
  simp only [obs, linear_batch, subtotal, profile]
  rw [Finset.sum_comm]

theorem pinned_batch (hu : IsPrimitiveRoot u 3) (hw : IsPrimitiveRoot ω 26)
    (hv : ∀ j, v j ≠ 0) (i : Fin 29) (b : Bool) (d : ℕ) :
    pinned ω (batch (word i b) u v d) (d : ℂ) := by
  have h0 (j : ℕ) : lag (shore (word i b) u (v j)) 0 = 26*1 :=
    (signed_pins hu hw (hv j) i b).1
  have h1 (j : ℕ) : profile ω (shore (word i b) u (v j)) 0 = 1 :=
    (signed_pins hu hw (hv j) i b).2.1
  have h2 (j : ℕ) : profile ω (shore (word i b) u (v j)) 13 = 27*1 :=
    (signed_pins hu hw (hv j) i b).2.2
  refine ⟨?_, ?_, ?_⟩
  · simp [batch, h0, nsmul_eq_mul, mul_comm]
  · rw [linear_batch]
    simp [h1]
  · rw [linear_batch]
    simp [h2, nsmul_eq_mul, mul_comm]

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.HalfGuard
