module

public import RFT31GraphStatement
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus

variable {ι : Type} [Fintype ι]

/-- Distinct values attained by the level function. -/
noncomputable abbrev levels (b : ι → ℤ) : Finset ℤ := Finset.univ.image b

/-- Sum over indices at one prescribed level. -/
noncomputable abbrev band (b : ι → ℤ) (f : ι → ℂ) (t : ℤ) : ℂ :=
  ∑ i with b i = t, f i

theorem levels_mem {b : ι → ℤ} {f : ι → ℂ} {t : ℤ} (h : band b f t ≠ 0) :
    t ∈ levels b := by
  by_contra he
  apply h
  apply Finset.sum_eq_zero
  intro i hi
  obtain ⟨hu, hv⟩ := Finset.mem_filter.mp hi
  exact False.elim (he (Finset.mem_image.mpr ⟨i, hu, hv⟩))

theorem band_total (b : ι → ℤ) (f : ι → ℂ) :
    (∑ t ∈ levels b, band b f t) = ∑ i, f i :=
  Finset.sum_fiberwise_of_maps_to (fun _ hi => Finset.mem_image_of_mem b hi) f

theorem band_jump (b : ι → ℤ) (f : ι → ℂ) (r : ℤ) :
    (∑ t ∈ levels b, band b f (t + r) * (starRingEnd ℂ) (band b f t)) =
    ∑ j, ∑ i, if b i - b j = r then f i * (starRingEnd ℂ) (f j) else 0 := by
  let g (j : ι) := band b f (b j + r) * (starRingEnd ℂ) (f j)
  calc
    _ = ∑ t ∈ levels b, ∑ j with b j = t, g j := by
      refine Finset.sum_congr rfl ?_
      intro t _
      unfold band
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j hj
      dsimp only [g]
      rw [(Finset.mem_filter.mp hj).2]
    _ = ∑ j, g j := band_total b g
    _ = _ := by
      refine Finset.sum_congr rfl ?_
      intro j _
      dsimp only [g, band]
      rw [Finset.sum_mul, Finset.sum_filter]
      refine Finset.sum_congr rfl ?_
      intro i _
      simp only [show b i - b j = r ↔ b i = b j + r by omega]

end Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus
