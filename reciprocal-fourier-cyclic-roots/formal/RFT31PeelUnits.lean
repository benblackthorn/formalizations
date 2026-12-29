module

public import RFT31PeelCompose

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower

variable {ρ δ ε x y u v : ℂ} {s : ℕ}

theorem remove_unit {N : ℕ} (hρ : IsPrimitiveRoot ρ N) (hn : N ≠ 0)
    (hd : δ ∈ palette ρ) (hu : mass δ = 1) : removes ρ δ := by
  have hz : δ ≠ 0 := fun he => by rw [he, mass, zero_mul] at hu; exact zero_ne_one hu
  have div (z : ℂ) (h : z ∈ palette ρ) : cut ρ δ z := by
    refine ⟨(starRingEnd ℂ) δ * z, (palette ρ).mul_mem (star_mem hρ hn hd) h, ?_⟩
    rw [← mul_assoc, show δ * (starRingEnd ℂ) δ = 1 from hu, one_mul]
  exact remove_of_cut hd hz fun x y _ hx hy _ _ => ⟨div x hx, div y hy⟩

theorem remove_pow {N : ℕ} (hρ : IsPrimitiveRoot ρ N) (hn : N ≠ 0)
    (hd : removes ρ δ) (m : ℕ) : removes ρ (δ ^ m) := by
  induction m with
  | zero =>
    rw [pow_zero]
    exact remove_unit hρ hn (palette ρ).one_mem (by simp [mass])
  | succ m ih =>
    rw [pow_succ]
    exact remove_mul hρ hn ih hd

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower
