module

public import RFT31AmplitudeStatement
public import RFT31PeelRoot

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Amplitude

open CongruenceTorus CongruenceTorus.Indexed

variable {n : ℕ} [NeZero n] {a s : ℕ} {ρ u ω : ℂ} {v x : ZMod n → ℂ}

theorem scale_square (hu : IsPrimitiveRoot u 3) : (u-u^2)^2 = -3 := by
  linear_combination (u^2-3*u+3) * triangle hu

theorem scale_sign (hρ : IsPrimitiveRoot ρ (3 ^ (s+1))) (hu : IsPrimitiveRoot u 3)
    (a : ℕ) : lambda ρ s ^ a = (u-u^2)^a ∨ lambda ρ s ^ a = -((u-u^2)^a) := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  calc
    _ = (lambda ρ s ^ 2)^a := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ = ((u-u^2)^2)^a := by rw [lambda_square hρ, scale_square hu]
    _ = _ := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]

/-- The choice between the two primitive cube roots only alters a sign. -/
theorem orient (hρ : IsPrimitiveRoot ρ (3 ^ (s+1))) (hu : IsPrimitiveRoot u 3)
    (h : alternating v = lambda ρ s ^ a * ordinary v ∨
         alternating v = -(lambda ρ s ^ a * ordinary v)) :
    ratio a v u := by
  unfold ratio
  rcases scale_sign hρ hu a with he | he
  · rw [he] at h
    exact h
  · rw [he, neg_mul, neg_neg] at h
    exact h.elim Or.inr Or.inl

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Amplitude
