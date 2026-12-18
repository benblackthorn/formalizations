module

public import ConductorDescent.Applications.MotionAxes
public import ConductorDescent.Applications.MotionReflection

/-!
# Moving the modulo-four test between masks

For a common dilation every displacement inventory is read at
the corresponding old lag. For reflection the high bit of an
odd site changes as the height is negated. Reversing the edge
preserves the displacement.
-/

public section

namespace ConductorDescent.Motion

variable {U V : Heights} {a : ZMod 29}

theorem Counts.swap (h : Counts 4 U V) : Counts 4 V U := by
  refine ⟨h.second, h.first, fun f hf t => ?_⟩
  rw [add_comm]
  exact h.lags f hf t

theorem Counts.read (h : Counts 4 U V) (ha : a ≠ 0) (b e : ZMod 29) :
    Counts 4 (U ∘ axis ha b) (V ∘ axis ha e) := by
  constructor
  · intro f hf
    exact (Equiv.sum_comp (axis ha b) (fun i => f (U i % 4))).symm ▸ h.first f hf
  · intro f hf
    exact (Equiv.sum_comp (axis ha e) (fun i => f (V i % 4))).symm ▸ h.second f hf
  intro f hf t
  have he (X : Heights) (d : ZMod 29) :
      (∑ i, f (difference (X ∘ axis ha d) t i % 4)) =
      ∑ i, f (difference X (axis ha 0 t) i % 4) := by
    rw [← Equiv.sum_comp (axis ha d) (fun i => f (difference X (axis ha 0 t) i % 4))]
    simp only [difference, Function.comp_apply, axis_mul]
  rw [he, he]
  exact h.lags f hf _

theorem Counts.reflected (h : Counts 4 U V) : Counts 4 U (recode id (reverse V)) := by
  refine ⟨h.first, fun f hf => ?_, fun f hf t => ?_⟩
  · have he := h.second (fun x => f (-x % 4)) (by rw [neg_zero, Int.zero_emod, hf])
    rw [← Equiv.sum_comp (Equiv.inv (CyclicTime 29)) (fun i => f (-(V i % 4) % 4))] at he
    have hh (i : CyclicTime 29) : recode id (reverse V) i % 4 = -(V i⁻¹ % 4) % 4 := by
      change (-V i⁻¹ % 4) % 4 = -(V i⁻¹ % 4) % 4
      omega
    simp_rw [hh]
    exact he
  have he (i : CyclicTime 29) :
      difference (recode id (reverse V)) t i % 4 = difference V t (start t i) % 4 := by
    rw [← reverse_difference, difference, difference]
    simp only [recode, id_eq]
    omega
  simp_rw [he]
  rw [Equiv.sum_comp (start t) (fun i => f (difference V t i % 4))]
  exact h.lags f hf t

theorem Unsplit.read {e : Equiv.Perm (CyclicTime 29)} (h : Unsplit 4 (U ∘ e)) :
    Unsplit 4 U := by
  intro i j hij
  obtain ⟨i, rfl⟩ := e.surjective i
  obtain ⟨j, rfl⟩ := e.surjective j
  exact h i j hij

theorem Unsplit.reflected (h : Unsplit 4 (recode id (reverse V))) : Unsplit 4 V := by
  intro i j hij
  have he := h i⁻¹ j⁻¹
  simp only [recode, id_eq, reverse, inv_inv] at he
  omega

end ConductorDescent.Motion
