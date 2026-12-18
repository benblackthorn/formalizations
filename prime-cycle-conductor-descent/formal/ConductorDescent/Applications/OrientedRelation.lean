module

public import ConductorDescent.Applications.DiagonalPacking

/-!
# Choosing the dependent class

A relation among three nonidentity labels whose orders are prime
to three cannot stay in one class up to inversion. Choose an entry
alone in its class as the dependent one.
-/

public section

namespace ConductorDescent

private theorem not_one_class {x y z : ℂ} (ny : y ≠ 0) (nz : z ≠ 0)
    (hy : y ≠ 1) (hz : z ^ 3 ≠ 1) (he : x / y = z)
    (hx : orientedLabel x = orientedLabel z) : orientedLabel y ≠ orientedLabel z := by
  have he' := (div_eq_iff ny).mp he
  rcases oriented_equal hx with hx | hx
  · exact (hy (mul_left_cancel₀ nz (he'.symm.trans (by rw [hx, mul_one])))).elim
  intro h
  rcases oriented_equal h with h | h
  · have ht := hx.symm.trans (he'.trans (by rw [h] : z * y = z * z))
    apply hz
    rw [pow_succ, sq, ← ht, inv_mul_cancel₀ nz]
  have hz' : z = 1 := by rw [← he, hx, ← h, div_self ny]
  exact hz (by rw [hz', one_pow])

/-- Any ratio relation among nontrivial labels saves one bit
unless the output has order three. -/
theorem related_angles {S : Finset ℂ} {b : ℕ}
    (hc : ((S.image orientedLabel).erase 1).card ≤ b + 1)
    (hu : ∀ w ∈ S, ‖w‖ = 1) {x y z : ℂ} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (gx : x ≠ 1) (gy : y ≠ 1) (gz : z ^ 3 ≠ 1) (he : x / y = z) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 2 * 4 ^ b ∧ ∃ h : ℂ → ℝ, ShortAngles S d h := by
  have hz' : z ≠ 1 := fun e => gz (by rw [e, one_pow])
  have ny : y ≠ 0 := norm_ne_zero_iff.mp (by rw [hu _ hy]; exact one_ne_zero)
  have nz : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hu _ hz]; exact one_ne_zero)
  have hm (v : ℂ) (hv : v ∈ S) := Finset.mem_image_of_mem orientedLabel hv
  by_cases h : orientedLabel x = orientedLabel z
  · have h' := not_one_class ny nz gy gz he h
    exact diagonal_angles hc (hm _ hx) (hm _ hz) hy (hu _ hx) (hu _ hz) gy
      (by rw [h]; exact Ne.symm h') (Ne.symm h')
      ((div_eq_iff nz).mpr (((div_eq_iff ny).mp he).trans (mul_comm _ _)))
  by_cases k : orientedLabel y = orientedLabel z
  · exact diagonal_angles (y := y⁻¹) hc (hm _ hz) (by rw [oriented_inv]; exact hm _ hy)
      hx (hu _ hz) (by rw [norm_inv, hu _ hy, inv_one]) gx (Ne.symm h)
      (by rw [oriented_inv, k]; exact Ne.symm h)
      (by rw [div_inv_eq_mul]; exact ((div_eq_iff ny).mp he).symm)
  exact diagonal_angles hc (hm _ hx) (hm _ hy) hz (hu _ hx) (hu _ hy) hz' h k he

end ConductorDescent
