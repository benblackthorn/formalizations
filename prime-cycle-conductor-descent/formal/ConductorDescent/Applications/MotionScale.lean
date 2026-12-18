module

public import ConductorDescent.Applications.MotionFrame

/-!
# Dividing out a common height

The same pentagons work after division by a nonzero integer.
The proof concerns the occurrence lists and does not choose a
root of a variable unit parameter.
-/

public section

namespace ConductorDescent.Motion

variable {ι : Type*} {r q : ℕ} {W : ι → ℂ} {H K : ι → ℤ} {u : ℤ}

theorem Partition.divide (h : Partition r W H) (hu : u ≠ 0)
    (he : ∀ i, H i = u * K i) : Partition r W K := by
  obtain ⟨e, a, b, ha, hb⟩ := h
  refine ⟨e, a, fun i => b i / u, ha, fun i j => ⟨(hb i j).1, ?_⟩⟩
  change K (e (i, j)) = b i / u
  rw [← (hb i j).2, he, Int.mul_ediv_cancel_left _ hu]

variable {A B : CyclicTime 29 → ℂ} {U V X Y : Heights}

private theorem scale_row (he : ∀ i, U i = u * X i) :
    ∀ i, completed U i = u * completed X i := by
  rintro (_ | i)
  · change 0 = u * 0
    rw [mul_zero]
  exact he i

private theorem scale_difference (he : ∀ i, U i = u * X i) (t : CyclicTime 29) :
    ∀ i, completed (difference U t) i = u * completed (difference X t) i := by
  apply scale_row
  intro i
  rw [difference, difference, he, he, mul_sub]

theorem Frame.divide (h : Frame A B U V q) (hu : u ≠ 0)
    (hx : ∀ i, U i = u * X i) (hy : ∀ i, V i = u * Y i) : Frame A B X Y q := by
  refine ⟨h.first, h.second, ⟨h.rows.1.divide hu (scale_row hx),
    h.rows.2.divide hu (scale_row hy)⟩, fun t ht => ?_⟩
  apply (h.lags t ht).divide hu
  rintro (i | i)
  · exact scale_difference hx t i
  exact scale_difference hy t i

end ConductorDescent.Motion
