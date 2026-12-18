module

public import ConductorDescent.Applications.MotionPartition

/-!
# Counting prescribed sets of heights
-/

public section

namespace ConductorDescent.Motion

variable {ι : Type*} [Fintype ι] {r : ℕ} {W : ι → ℂ} {H : ι → ℤ}

theorem Partition.mass (hp : Partition r W H) (f : ℤ → ℕ) : 5 ∣ ∑ i, f (H i) := by
  obtain ⟨e, _, b, _, he⟩ := hp
  rw [← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.dvd_sum fun i _ => ?_
  have hb (j) := (he i j).2
  simp only [hb, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  exact dvd_mul_right _ _

end ConductorDescent.Motion
