module

public import ConductorDescent.Applications.LeastSites
import ConductorDescent.Applications.MotionScale

/-!
# Primitive heights

Dividing by a positive common divisor keeps exactly the
same moving sites. At the minimum height bound every such
divisor is one.
-/

public section

namespace ConductorDescent.MinimalMotion

open Motion

/-- No integer greater than one divides all heights. -/
@[expose]
def Primitive (U V : Heights) : Prop :=
  ∀ d : ℕ, 1 < d → (∀ i, (d : ℤ) ∣ U i) → (∀ i, (d : ℤ) ∣ V i) → False

variable {A B : CyclicTime 29 → ℂ} {U V X : Heights} {r : ℕ}

theorem Least.radius (h : Least U V r) : 0 < r := by
  rcases positive.mp h.moving with ⟨i, hi⟩ | ⟨i, hi⟩
  · have := abs_le.mp (h.limited.1 i)
    omega
  have := abs_le.mp (h.limited.2 i)
  omega

private theorem divided {d : ℕ} (hd : 1 < d) (hu : ∀ i, (d : ℤ) ∣ U i)
    (hl : ∀ i, |U i| ≤ (r : ℤ)) :
    ∃ X, (∀ i, U i = (d : ℤ) * X i) ∧ support X = support U ∧
      ∀ i, |X i| ≤ ((r - 1 : ℕ) : ℤ) := by
  let X : Heights := fun i => U i / d
  have hn : (d : ℤ) ≠ 0 := by omega
  have he (i) : U i = d * X i := by
    rw [mul_comm]
    exact (Int.ediv_mul_cancel (hu i)).symm
  refine ⟨X, he, ?_, fun i => ?_⟩
  · ext i
    rw [mem_support, mem_support, he i, mul_ne_zero_iff, and_iff_right hn]
  have hb := hl i
  rw [he, abs_mul, abs_of_nonneg (Int.natCast_nonneg d)] at hb
  have hm := mul_le_mul_of_nonneg_right (by omega : (2 : ℤ) ≤ d) (abs_nonneg (X i))
  omega

theorem Least.primitive (h : Least U V r) (hf : Frame A B U V 5) : Primitive U V := by
  intro d hd hu hv
  obtain ⟨X, hx, h₁, hl⟩ := divided hd hu h.limited.1
  obtain ⟨Y, hy, h₂, hm⟩ := divided hd hv h.limited.2
  have hg := hf.divide (by omega : (d : ℤ) ≠ 0) hx hy
  have he : mass X Y = mass U V := by rw [mass, h₁, h₂, mass]
  have hb := h.lower (s := r - 1) hg (by rw [he]; exact h.moving) he.le ⟨hl, hm⟩
  have := h.radius
  omega

theorem Primitive.active (h : Primitive U V) : Active U ∨ Active V := by
  by_contra hn
  simp only [Active, not_or, not_exists, not_not] at hn
  exact h 5 (by decide) hn.1 hn.2

theorem Primitive.odd (h : Primitive U V) : ∃ i, Odd (U i) ∨ Odd (V i) := by
  by_contra! hn
  apply h 2 (by decide)
  · exact fun i => even_iff_two_dvd.mp (hn i).1
  exact fun i => even_iff_two_dvd.mp (hn i).2

end ConductorDescent.MinimalMotion
