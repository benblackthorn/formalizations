module

public import ConductorDescent.Applications.MotionAxes
public import ConductorDescent.Applications.MotionPermute

/-!
# Moving a full frame between masks

Simultaneous time changes carry each list partition along a
permutation. Reflection of the second row reads the corresponding
edges backwards and conjugates the completed row.
-/

public section

namespace ConductorDescent.Motion

variable {A B : CyclicTime 29 → ℂ} {U V : Heights} {a : ZMod 29} {q : ℕ}

theorem Frame.read (h : Frame A B U V q) (ha : a ≠ 0) (b e : ZMod 29) :
    Frame (A ∘ axis ha b) (B ∘ axis ha e) (U ∘ axis ha b) (V ∘ axis ha e) q := by
  refine ⟨fun _ => h.first _, fun _ => h.second _, ⟨h.rows.1.row _, h.rows.2.row _⟩,
    fun t ht => ?_⟩
  let d := Equiv.sumCongr (Equiv.optionCongr (axis ha b)) (Equiv.optionCongr (axis ha e))
  apply (h.lags _ (axis_ne ha ht)).read d
  · rintro ((_ | i) | (_ | i))
    · rfl
    · change A (axis ha b i) * star (A (axis ha b (i * t))) = _
      rw [axis_mul]
      rfl
    · rfl
    · change B (axis ha e i) * star (B (axis ha e (i * t))) = _
      rw [axis_mul]
      rfl
  rintro ((_ | i) | (_ | i))
  · rfl
  · change U (axis ha b i) - U (axis ha b (i * t)) = _
    rw [axis_mul]
    rfl
  · rfl
  · change V (axis ha e i) - V (axis ha e (i * t)) = _
    rw [axis_mul]
    rfl

theorem Frame.reflected (h : Frame A B U V q) : Frame A (Pooled.adjoint B) U (reverse V) q := by
  refine ⟨h.first, fun i => ?_, ⟨h.rows.1, h.rows.2.mirrored⟩, fun t ht => ?_⟩
  · change star (B i⁻¹) ^ q = 1
    rw [← star_pow, h.second i⁻¹, star_one]
  let d := Equiv.sumCongr (Equiv.refl (Option (CyclicTime 29))) (Equiv.optionCongr (start t))
  apply (h.lags t ht).read d
  · rintro (i | (_ | i))
    · rfl
    · rfl
    exact mirror_product B t i
  rintro (i | (_ | i))
  · rfl
  · rfl
  exact reverse_difference V t i

end ConductorDescent.Motion
