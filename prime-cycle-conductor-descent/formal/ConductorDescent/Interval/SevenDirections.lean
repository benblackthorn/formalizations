module

public import ConductorDescent.Interval.SevenLabels

/-!
# The two directions from the marked sites

When all six ratios are distinct the two inverse labels have a
unique source, the label one.
-/

public section

namespace ConductorDescent.Interval.Triangles

open Boundary Finset

variable {a b : ℂ}

/-- Both labels differ from one, they differ from each other, and
the two marked directions can be supplied only from label one. -/
@[expose]
def MarkedDirections (a b : ℂ) : Prop :=
  a ≠ 1 ∧ b ≠ 1 ∧ a ≠ b ∧
    ∀ x y : ℂ, (x = 1 ∨ x = a ∨ x = b) → (y = 1 ∨ y = a ∨ y = b) →
      (x / y = a⁻¹ ∨ x / y = b⁻¹) → x = 1

theorem mark_sources (na : a ≠ 0) (nb : b ≠ 0) (size : (ratios a b).card = 6) :
    MarkedDirections a b := by
  let F : Fin 6 → ℂ := ![a, a⁻¹, b, b⁻¹, a / b, b / a]
  have eq : univ.image F = ratios a b := by
    rw [show (univ : Finset (Fin 6)) = {0, 1, 2, 3, 4, 5} by decide]
    simp only [image_insert, image_singleton]
    rfl
  have inj : Function.Injective F := Set.injOn_univ.mp (by
    rw [← coe_univ]
    exact card_image_iff.mp (by rw [eq, size, card_univ, Fintype.card_fin]))
  have ha : a ≠ 1 := fun h => inj.ne (by decide : (0 : Fin 6) ≠ 1)
    (show a = a⁻¹ by rw [h, inv_one])
  have hb : b ≠ 1 := fun h => inj.ne (by decide : (2 : Fin 6) ≠ 3)
    (show b = b⁻¹ by rw [h, inv_one])
  have ext (i : Fin 6) (l : i ≠ 1) (r : i ≠ 3) :
      ¬ (F i = a⁻¹ ∨ F i = b⁻¹) :=
    fun h => h.elim (inj.ne l) (inj.ne r)
  have one : ¬ ((1 : ℂ) = a⁻¹ ∨ (1 : ℂ) = b⁻¹) := by simp [ha, hb]
  refine ⟨ha, hb, inj.ne (by decide : (0 : Fin 6) ≠ 2), fun x y hx hy h => ?_⟩
  rcases hx with rfl | rfl | rfl
  · rfl
  all_goals
    exfalso
    rcases hy with rfl | rfl | rfl <;>
      (try simp only [div_one, div_self na, div_self nb] at h) <;>
      first
      | exact one h
      | exact ext 0 (by decide) (by decide) h
      | exact ext 2 (by decide) (by decide) h
      | exact ext 4 (by decide) (by decide) h
      | exact ext 5 (by decide) (by decide) h

end ConductorDescent.Interval.Triangles
