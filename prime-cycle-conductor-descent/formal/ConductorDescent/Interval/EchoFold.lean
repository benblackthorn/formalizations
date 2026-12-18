module

public import ConductorDescent.Interval.EchoRecover
import ConductorDescent.Interval.MomentSingleton

/-!
# Folding the same-grade colour counts

An absent colour removes its rectangle. In a singleton
grade all other rectangles test one exact time difference.
-/

public section

namespace ConductorDescent.Interval.Echo

universe u v

open Finset Digits Triad Moment

/-- The time profile of one exponent. -/
@[expose]
noncomputable def site (A : Grid) (i c : Fin 7) (y : Nine.Three) : ℕ := A y (join i c)

/-- The contribution of one grade to the exact count at a colour difference. -/
@[expose]
noncomputable def total (A : Grid) (d i : Fin 7) : ℕ :=
  ∑ c, copies (site A i c) (site A i (c-d))

variable {A : Grid} {D : Strip} {m : Fin 7 → ℕ} {i : Fin 7}

private theorem size (a : Frame 9 m A D) (i c : Fin 7) :
    (∑ y, site A i c y) + (if i = 0 ∧ c = 0 then 1 else 0) = m i := by
  have eq : join i c = 0 ↔ i = 0 ∧ c = 0 :=
    (by decide : ∀ i c, join i c = 0 ↔ i = 0 ∧ c = 0) i c
  simpa only [site, eq, grade_join] using a.full (join i c)

private theorem entry (a : Frame 9 m A D) (h : m i = 1) (c d : Fin 7) :
    copies (site A i c) (site A i (c-d)) =
      if ¬ (i = 0 ∧ (c = 0 ∨ c = d)) ∧
        time (position A i (c-d)) - time (position A i c) = 1 then 1 else 0 := by
  have l := size a i c
  have r := size a i (c-d)
  rw [h] at l r
  simp only [sub_eq_zero] at r
  by_cases left : i = 0 ∧ c = 0
  · rw [ite_eq_left left] at l
    have z : ∑ y, site A i c y = 0 := by omega
    have no : ¬ ¬(i = 0 ∧ (c = 0 ∨ c = d)) := fun f => f ⟨left.1,.inl left.2⟩
    simp only [copies, vacant z, zero_mul, sum_const_zero, no, false_and, ite_false]
  by_cases right : i = 0 ∧ c = d
  · rw [ite_eq_left right] at r
    have z : ∑ y, site A i (c-d) y = 0 := by omega
    have no : ¬ ¬(i = 0 ∧ (c = 0 ∨ c = d)) := fun f => f ⟨right.1,.inr right.2⟩
    simp only [copies, vacant z, mul_zero, sum_const_zero, no, false_and, ite_false]
  rw [ite_eq_right left, add_zero] at l
  rw [ite_eq_right right, add_zero] at r
  have ok : ¬(i = 0 ∧ (c = 0 ∨ c = d)) := by tauto
  simp only [one l r, ok, not_false_eq_true, true_and]
  rfl

theorem single (a : Frame 9 m A D) (h : m i = 1) (d : Fin 7) :
    total A d i = hits (decide (i = 0)) d (first A i) := by
  simp only [total, hits, total_eq, expressed, recovered, entry a h, decide_eq_true_eq]

theorem missing (a : Frame 9 m A D) (h : m i = 0) (d : Fin 7) : total A d i = 0 := by
  have z (c : Fin 7) : ∑ y, site A i c y = 0 := by have := size a i c; omega
  simp [total, copies, vacant (z _)]

theorem full (A : Grid) (d : Fin 7) :
    mass A (Multiplicative.ofAdd 1) (join 0 d) = ∑ i, total A d i := by
  have eq : ∀ i c e, join i c - join 0 e = join i (c-e) := by decide +kernel
  rw [mass, ← Equiv.sum_comp digits, Fintype.sum_prod_type]
  simp only [digits, Equiv.coe_fn_mk, eq]
  rfl

end ConductorDescent.Interval.Echo
