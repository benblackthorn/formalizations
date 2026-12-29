module

public import RFT31PeelResiduePair

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower

variable {ρ δ ε x y u v : ℂ} {s : ℕ}

/-- The cut needed to divide is a statement inside the order. Cancellation
in the ambient field then gives the exact quotient identity. -/
theorem remove_of_cut (hd : δ ∈ palette ρ) (hn : δ ≠ 0)
    (h : ∀ x y t : ℂ, x ∈ palette ρ → y ∈ palette ρ → t ∈ palette ρ →
      mass x + mass y = mass δ * t → cut ρ δ x ∧ cut ρ δ y) :
    removes ρ δ := by
  refine ⟨hd, hn, ?_⟩
  intro x y t hx hy ht he
  obtain ⟨⟨a, ha, hxa⟩, ⟨b, hb, hyb⟩⟩ := h x y t hx hy ht he
  refine ⟨a, b, ha, hb, hxa, hyb, ?_⟩
  rw [hxa, hyb, mass_mul, mass_mul, ← mul_add] at he
  exact mul_left_cancel₀ (mass_ne hn) he

theorem base (hρ : IsPrimitiveRoot ρ (3 ^ (s+1))) : removes ρ (ρ - 1) := by
  have hn : 1 < (3 : ℕ) ^ (s+1) := by
    have h := pow_pos (by decide : 0 < (3 : ℕ)) s
    rw [pow_succ]
    omega
  have hd := (palette ρ).sub_mem (color ρ) (palette ρ).one_mem
  apply remove_of_cut hd (sub_ne_zero.mpr (hρ.ne_one hn))
  intro x y t hx hy ht he
  apply split_pair hρ hx hy
  rw [he, mass]
  exact ((cut.self _ _).mul (star_mem hρ (by omega) hd)).mul ht

theorem remove_mul {N : ℕ} (hρ : IsPrimitiveRoot ρ N) (hn : N ≠ 0)
    (hd : removes ρ δ) (he : removes ρ ε) : removes ρ (δ * ε) := by
  refine ⟨(palette ρ).mul_mem hd.1 he.1, mul_ne_zero hd.2.1 he.2.1, ?_⟩
  intro x y t hx hy ht h
  rw [mass_mul, mul_assoc] at h
  have hf := (palette ρ).mul_mem (mass_mem hρ hn he.1) ht
  obtain ⟨a, b, ha, hb, hu, hv, hab⟩ := hd.2.2 x y _ hx hy hf h
  obtain ⟨c, d, hc, hD, hi, hj, hcd⟩ := he.2.2 a b t ha hb ht hab
  exact ⟨c, d, hc, hD, by rw [hu, hi, mul_assoc], by rw [hv, hj, mul_assoc], hcd⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower
