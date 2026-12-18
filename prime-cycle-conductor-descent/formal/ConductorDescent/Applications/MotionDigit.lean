module

public import ConductorDescent.Applications.MotionPartition
import ConductorDescent.Applications.DigitMoments

/-!
# The first three moments on each height class

A weight depending on height is constant on a pentagon.
The digit sum of any positive power below four vanishes
on each pentagon, even at a higher prime-power alphabet.
-/

public section

namespace ConductorDescent.Motion

variable {ι : Type*} [Fintype ι] {r k n : ℕ} {W : ι → ℂ} {H : ι → ℤ} {ζ : ℂ}

private theorem five_moments (hk : k = 1 ∨ k = 2 ∨ k = 3) :
    ∀ a b : ZMod 5, ∑ j : Fin 5, (a + b * (j.val : ZMod 5)) ^ k = 0 := by
  rcases hk with rfl | rfl | rfl <;> decide

private theorem small_moment (hζ : IsPrimitiveRoot ζ (5 ^ (n + 1)))
    (e : ι → ℕ) (hz : ∑ i, ζ ^ e i = 0) (hk : k = 1 ∨ k = 2 ∨ k = 3) :
    ∑ i, (e i : ZMod 5) ^ k = 0 := by
  refine transfer_prime_power (by decide) hζ (fun m => (m : ZMod 5) ^ k) ?_ ?_ e hz
  · intro m
    rw [residue_period (dvd_pow_self _ (Nat.succ_ne_zero n))]
  intro a _
  simp_rw [Nat.cast_add, Nat.cast_mul]
  exact five_moments hk _ _

theorem Partition.weighted_digits (h : Partition r W H)
    (hζ : IsPrimitiveRoot ζ (5 ^ (n + 1))) (e : ι → ℕ) (he : ∀ i, W i = ζ ^ e i)
    (hk : k = 1 ∨ k = 2 ∨ k = 3) (f : ℤ → ZMod 5) :
    ∑ i, f (H i) * (e i : ZMod 5) ^ k = 0 := by
  obtain ⟨d, a, b, _, hd⟩ := h
  rw [← d.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hc (j) := (hd i j).2
  simp_rw [hc]
  have hz : ∑ j, ζ ^ e (d (i, j)) = 0 := by
    have ha (j) := (hd i j).1
    simp_rw [← he, ha]
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j => Boundary.root 5 ^ j),
      (Boundary.root_primitive 5 (by decide)).geom_sum_eq_zero (by decide), mul_zero]
  rw [← Finset.mul_sum, small_moment hζ (fun j => e (d (i, j))) hz hk, mul_zero]

end ConductorDescent.Motion
