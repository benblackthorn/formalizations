module

public import RFT31PeelTwist

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower

variable {ρ δ ε x y u v : ℂ} {s : ℕ}

theorem ladder (hρ : IsPrimitiveRoot ρ (3 ^ (s+1))) (r : ℕ) (hr : r ≤ s) :
    ∀ x : ℂ, IsPrimitiveRoot x (3 ^ (s+1)) → removes ρ (x ^ (3^r) - 1) := by
  have hn : (3 : ℕ) ^ (s+1) ≠ 0 := pow_ne_zero _ (by decide)
  let : NeZero ((3 : ℕ) ^ (s+1)) := ⟨hn⟩
  induction r with
  | zero =>
    intro x hx
    simpa only [pow_zero, pow_one, removes, same_palette hρ hx] using base hx
  | succ r ih =>
    intro x hx
    obtain ⟨z, hz, he⟩ := twist hr hx 1
    obtain ⟨w, hw, hf⟩ := twist hr hx 2
    rw [pow_one] at he
    have ht := ih (by omega : r ≤ s)
    have h := remove_mul hρ hn (remove_mul hρ hn (ht x hx) (ht z hz)) (ht w hw)
    rw [he, hf, factor (third_root hx)] at h
    rw [pow_succ 3 r, pow_mul]
    exact h

theorem remove_lambda (hρ : IsPrimitiveRoot ρ (3 ^ (s+1))) :
    removes ρ (lambda ρ s) := by
  have hn : (3 : ℕ) ^ (s+1) ≠ 0 := pow_ne_zero _ (by decide)
  have hu : mass (-third ρ s) = 1 := by
    rw [mass, map_neg, neg_mul_neg]
    exact unit_mass (third_root hρ) (by decide)
  have hd := remove_unit hρ hn ((palette ρ).neg_mem (third_mem ρ s)) hu
  have he : lambda ρ s = -third ρ s * (third ρ s - 1) := by rw [lambda]; ring
  rw [he]
  exact remove_mul hρ hn hd (ladder hρ s le_rfl ρ hρ)

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower
