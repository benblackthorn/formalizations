module

public import RFT31PeelRoot

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower

variable {ρ δ ε x y u v : ℂ} {s : ℕ}

theorem lambda_odd (hρ : IsPrimitiveRoot ρ (3 ^ (s+1))) :
    cut ρ 2 (lambda ρ s - 1) := by
  refine ⟨third ρ s, third_mem ρ s, ?_⟩
  rw [lambda]
  linear_combination -(triangle (third_root hρ))

/-- This is divisibility in the entire order, not at a single prime over 2. -/
theorem half_difference (hρ : IsPrimitiveRoot ρ (3 ^ (s+1))) (a : ℕ)
    (hx : x ∈ palette ρ) (h : cut ρ 2 (lambda ρ s ^ a * x - y)) :
    cut ρ 2 (x - y) := by
  have hc := (cut.pow (remove_lambda hρ).1 (lambda_odd hρ) a).mul hx
  rw [show x - y = (lambda ρ s ^ a * x - y) - (lambda ρ s ^ a - 1) * x by ring]
  exact h.sub hc

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower
