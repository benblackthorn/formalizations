module

public import RFT31PeelStatement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower

variable {ρ δ ε x y u v : ℂ} {s : ℕ}

theorem color (ρ : ℂ) : ρ ∈ palette ρ :=
  Subring.subset_closure (Set.mem_singleton _)

theorem mass_mul (x y : ℂ) : mass (x * y) = mass x * mass y := by
  rw [mass, mass, mass, map_mul]
  ring

theorem mass_ne (hx : x ≠ 0) : mass x ≠ 0 :=
  mul_ne_zero hx (fun he => hx ((starRingEnd ℂ).injective (he.trans (map_zero _).symm)))

theorem unit_mass {N : ℕ} (hρ : IsPrimitiveRoot ρ N) (hn : N ≠ 0) :
    mass ρ = 1 := by
  rw [mass, mul_comm, Complex.conj_mul', Complex.norm_eq_one_of_pow_eq_one
    hρ.pow_eq_one hn]
  simp

theorem star_color {N : ℕ} (hρ : IsPrimitiveRoot ρ N) (hn : N ≠ 0) :
    (starRingEnd ℂ) ρ ∈ palette ρ := by
  have he : (starRingEnd ℂ) ρ = ρ ^ (N - 1) := by
    apply mul_left_cancel₀ (hρ.ne_zero hn)
    change mass ρ = _
    rw [unit_mass hρ hn, ← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hn),
      hρ.pow_eq_one]
  rw [he]
  exact (palette ρ).pow_mem (color ρ) _

theorem star_mem {N : ℕ} (hρ : IsPrimitiveRoot ρ N) (hn : N ≠ 0)
    (hx : x ∈ palette ρ) : (starRingEnd ℂ) x ∈ palette ρ := by
  have h : palette ρ ≤ (palette ρ).comap (starRingEnd ℂ) := by
    apply Subring.closure_le.mpr
    exact Set.singleton_subset_iff.mpr (star_color hρ hn)
  exact h hx

theorem mass_mem {N : ℕ} (hρ : IsPrimitiveRoot ρ N) (hn : N ≠ 0)
    (hx : x ∈ palette ρ) : mass x ∈ palette ρ :=
  (palette ρ).mul_mem hx (star_mem hρ hn hx)

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower
