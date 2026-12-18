module

public import ConductorDescent.Census24.OddRegisters

/-!
# A common change of alphabet

The remaining comparisons can share a two-column record when
the alphabets differ by a simultaneous multiplication by a unit.
The proof allows a separate choice for each surviving pair.
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

namespace Parity

variable {q : ℕ} {u v : Word q} (e : (Digit q)ˣ)

/-- Multiply all digits by the inverse of the given unit. -/
@[expose]
def rescale (u : Word q) : Word q := fun i => ↑e⁻¹ * u i

private theorem rescale_eq (u : Word q) (i : ZMod 24) (d : Digit q) :
    rescale e u i = d ↔ u i = e*d := by
  rw [← e.mul_right_inj (b := rescale e u i), rescale, ← mul_assoc, Units.mul_inv, one_mul]

private theorem fixed_rescale (u : Word q) (d : Digit q) :
    fixed (rescale e u) d = fixed u (e*d) := by
  have he : e*d = 0 ↔ d = 0 := by
    simpa only [mul_zero] using e.mul_right_inj (b := d) (c := 0)
  simp only [fixed, number, mark, rescale_eq, he]

theorem rescale_complete (hu : Complete u) : Complete (rescale e u) := by
  intro d f he
  change fixed _ _ = fixed _ _
  rw [fixed_rescale, fixed_rescale]
  exact hu _ _ (by rw [mul_left_comm, he, mul_left_comm])

theorem rescale_pooled (hp : Pooled u v) : Pooled (rescale e u) (rescale e v) := by
  have hh (w : Word q) (t : ZMod 24) :
      differences (rescale e w) t = rescale e (differences w t) := by
    funext i
    simp only [differences, rescale, mul_sub]
  rw [pooled_iff] at hp ⊢
  intro t ht d f he
  simp only [hh, fixed_rescale]
  exact hp _ ht _ _ (by rw [mul_left_comm, he, mul_left_comm])

theorem rescale_columns (u : Word q) (j : ZMod 2) (d : Digit q) :
    columns 2 (rescale e u) j d = columns 2 u j (e*d) := by
  simp only [columns, rescale_eq]

end Parity

end ConductorDescent.Census24.OddLabels
