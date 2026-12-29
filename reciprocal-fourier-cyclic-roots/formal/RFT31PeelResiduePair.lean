module

public import RFT31PeelPlace
public import RFT31PeelCubic

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower

variable {ρ δ ε x y u v : ℂ} {s : ℕ}

/-- An equal valuation cannot let the two nonzero squares cancel. -/
theorem mod_three :
    ∀ i j : ZMod 3, i ^ 2 + j ^ 2 = 0 → i = 0 ∧ j = 0 := by decide

theorem split_pair (hρ : IsPrimitiveRoot ρ (3 ^ (s+1))) (hx : x ∈ palette ρ)
    (hy : y ∈ palette ρ) (h : cut ρ (ρ - 1) (mass x + mass y)) :
    cut ρ (ρ - 1) x ∧ cut ρ (ρ - 1) y := by
  have hn : (3 : ℕ) ^ (s+1) ≠ 0 := pow_ne_zero _ (by decide)
  obtain ⟨m, hm⟩ := int_representative hx
  obtain ⟨k, hk⟩ := int_representative hy
  have hp := (square_residue hρ hn hx hm).add (square_residue hρ hn hy hk)
  have he : cut ρ (ρ - 1) (((m ^ 2 + k ^ 2 : ℤ)) : ℂ) := by
    rw [Int.cast_add, Int.cast_pow, Int.cast_pow,
      show (m : ℂ)^2 + (k : ℂ)^2 = (mass x + mass y) -
        ((mass x - (m : ℂ)^2) + (mass y - (k : ℂ)^2)) by ring]
    exact h.sub hp
  have hz := reduce_int hρ he
  rw [Int.cast_add, Int.cast_pow, Int.cast_pow] at hz
  obtain ⟨hm0, hk0⟩ := mod_three _ _ hz
  exact ⟨by simpa only [sub_add_cancel] using hm.add (lift_zero hρ hm0),
    by simpa only [sub_add_cancel] using hk.add (lift_zero hρ hk0)⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower
