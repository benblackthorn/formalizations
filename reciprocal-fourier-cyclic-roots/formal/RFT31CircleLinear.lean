module

public import RFT31CircleBand

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle

open CongruenceTorus

variable {b r : ℕ} [NeZero b] {f g : ℂ → ℂ} {t : ℂ}

theorem add (hf : band b r f) (hg : band b r g) :
    band b r (fun z => f z + g z) := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨d, hd⟩ := hg
  refine ⟨fun j => c j + d j, fun t ht => ?_⟩
  simp only [mul_add, Finset.sum_add_distrib, hc t ht, hd t ht]

theorem left (a : ℂ) (hf : band b r f) : band b r (fun z => a * f z) := by
  obtain ⟨c, hc⟩ := hf
  refine ⟨fun j => a * c j, fun t ht => ?_⟩
  rw [mul_left_comm (t ^ r), ← hc t ht, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem total {ι : Type} (S : Finset ι) (F : ι → ℂ → ℂ) (h : ∀ i, band b r (F i)) :
    band b r (fun z => ∑ i ∈ S, F i z) := by
  unfold band at h
  choose c hc using h
  refine ⟨fun j => ∑ i ∈ S, c i j, fun t ht => ?_⟩
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => hc i t ht

theorem interpolates_constant {c : ℂ} (hr : r < b) (hf : band b r f)
    (he : ∀ z : ℂ, z ^ b = 1 → f z = c) (ht : t ≠ 0) : f t = c :=
  interpolate hf (constant hr c) he ht

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle
