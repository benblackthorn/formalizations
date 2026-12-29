module

public import RFT31PeelCuts
public import RFT31PeelOrder

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower

variable {ρ δ ε x y u v : ℂ} {s : ℕ}

theorem int_representative (hx : x ∈ palette ρ) :
    ∃ m : ℤ, cut ρ (ρ - 1) (x - m) := by
  induction hx using Subring.closure_induction with
  | mem x hx =>
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact ⟨1, by rw [Int.cast_one]; exact cut.self _ _⟩
  | zero => exact ⟨0, by rw [Int.cast_zero, sub_self]; exact cut.zero _ _⟩
  | one => exact ⟨1, by rw [Int.cast_one, sub_self]; exact cut.zero _ _⟩
  | neg x _ ih =>
    obtain ⟨m, hm⟩ := ih
    exact ⟨-m, by rw [Int.cast_neg, show -x - -(m : ℂ) = -(x - m) by ring]; exact hm.neg⟩
  | add x y _ _ ih ij =>
    obtain ⟨m, hm⟩ := ih
    obtain ⟨k, hk⟩ := ij
    refine ⟨m+k, ?_⟩
    rw [Int.cast_add, show x+y-((m : ℂ)+k) = (x-m)+(y-k) by ring]
    exact hm.add hk
  | mul x y hx _ ih ij =>
    obtain ⟨m, hm⟩ := ih
    obtain ⟨k, hk⟩ := ij
    exact ⟨m*k, by rw [Int.cast_mul]; exact cut.prod hx (intCast_mem (palette ρ) k) hm hk⟩

theorem star_residue {N : ℕ} (hρ : IsPrimitiveRoot ρ N) (hn : N ≠ 0)
    (hx : cut ρ (ρ - 1) x) : cut ρ (ρ - 1) ((starRingEnd ℂ) x) := by
  obtain ⟨a, ha, rfl⟩ := hx
  have hs : (starRingEnd ℂ) ρ - 1 = (ρ - 1) * -(starRingEnd ℂ) ρ := by
    rw [mul_neg, sub_mul, one_mul, show ρ * (starRingEnd ℂ) ρ = 1 from unit_mass hρ hn]
    ring
  rw [map_mul, map_sub, map_one, hs]
  exact ((cut.self _ _).mul ((palette ρ).neg_mem (star_color hρ hn))).mul
    (star_mem hρ hn ha)

theorem square_residue {N : ℕ} (hρ : IsPrimitiveRoot ρ N) (hn : N ≠ 0)
    {m : ℤ} (hx : x ∈ palette ρ) (hm : cut ρ (ρ - 1) (x - m)) :
    cut ρ (ρ - 1) (mass x - (m : ℂ)^2) := by
  have hh := star_residue hρ hn hm
  rw [map_sub, map_intCast] at hh
  rw [sq]
  exact cut.prod hx (intCast_mem (palette ρ) m) hm hh

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower
