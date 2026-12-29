module

public import RFT31AmplitudeIntegral
public import RFT31AmplitudeFrequency
public import RFT31CubeStatement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Amplitude

open CongruenceTorus CongruenceTorus.Indexed

variable {n : ℕ} [NeZero n] {a s : ℕ} {ρ u ω : ℂ} {v x : ZMod n → ℂ}

theorem each_residue {z : ℂ} (hρ : IsPrimitiveRoot ρ (3 ^ (s+1)))
    (hz : z ^ (3 ^ (s+1)) = 1) : cut ρ (ρ - 1) (z - 1) := by
  obtain ⟨j, _, rfl⟩ := hρ.eq_pow_of_pow_eq_one hz
  exact cut.pow (color ρ) (cut.self _ _) j

theorem ordinary_residue (hρ : IsPrimitiveRoot ρ (3 ^ (s+1)))
    (hv : fixedOrder v (3 ^ (s+1))) :
    cut ρ (ρ - 1) (ordinary v - (n : ℂ)) := by
  have h : cut ρ (ρ - 1) (∑ j, (v j - 1)) :=
    cut_sum _ _ fun j _ => each_residue hρ (hv.2 j)
  simpa [Finset.sum_sub_distrib, ordinary, ZMod.card] using h

theorem positive_excluded (hρ : IsPrimitiveRoot ρ (3 ^ (s+1))) (hp : 0 < a)
    (ha : n + 1 = 3 ^ a) (hv : fixedOrder v (3 ^ (s+1))) :
    ordinary v ^ (3 ^ (s+1)) ≠ 1 := by
  intro hc
  have h1 : cut ρ (ρ - 1) ((n : ℂ) + 1) := by
    rw [cast_length ha]
    obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    rw [hb, pow_succ']
    exact (reduce_three hρ).mul ((palette ρ).pow_mem
      (by simp) b)
  have h2 : cut ρ (ρ - 1) ((2 : ℤ) : ℂ) := by
    rw [show ((2 : ℤ) : ℂ) = (ordinary v - n + (n+1 : ℂ)) - (ordinary v - 1) by
      norm_num; ring]
    exact ((ordinary_residue hρ hv).add h1).sub (each_residue hρ hc)
  exact (by decide : ((2 : ℤ) : ZMod 3) ≠ 0) (reduce_int hρ h2)

theorem negative (hρ : IsPrimitiveRoot ρ (3 ^ (s+1))) (hp : 0 < a)
    (ha : n + 1 = 3 ^ a) (hv : fixedOrder v (3 ^ (s+1)))
    (hc : Diagonal.signedColor s (ordinary v)) :
    ∃ z : ℂ, z ^ (3 ^ (s+1)) = 1 ∧ ordinary v = -z := by
  obtain ⟨z, hz, he | he⟩ := hc
  · exact (positive_excluded hρ hp ha hv (by rw [he, hz])).elim
  · exact ⟨z, hz, he⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Amplitude
