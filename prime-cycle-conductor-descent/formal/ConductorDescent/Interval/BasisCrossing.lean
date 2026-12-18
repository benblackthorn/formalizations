module

public import ConductorDescent.Interval.BasisArrows
public import ConductorDescent.Interval.BasisBinary

/-!
# One crossing comparison at no determinant cost

Within each row, the vanishing incidences require only that some
coordinates coincide. Two independent maps can preserve these
coincidences while giving a shared nonzero difference the value one.
-/

public section

namespace ConductorDescent.Interval.Basis

universe u v

open Boundary Finset Labels Motion Matrix
open scoped Classical

variable {E : Type} [AddCommGroup E] {e f : Ends}

private theorem rise {a b : E} (nz : a - b ≠ 0) :
    ∃ g : E → ℤ, g 0 = 0 ∧ g a - g b = 1 := by
  have ne := sub_ne_zero.mp nz
  by_cases eq : a = 0
  · subst a
    exact ⟨fun z => if z = 0 then 0 else -1, by simp, by simp [ne.symm]⟩
  exact ⟨fun z => if z = a then 1 else 0, by simp [Ne.symm eq], by simp [ne.symm]⟩

/-- All single incidences and one specified crossing comparison. -/
@[expose]
def Cross (e f : Ends) (r : Row Place) : Prop :=
  (∃ s, r = arrow Sum.inl s) ∨ (∃ t, r = arrow Sum.inr t) ∨
    r = arrow Sum.inl e - arrow Sum.inr f

private theorem choose_maps (e f : Ends) {x : Place → E} (nz : x ≠ 0) :
    ∃ g h : E → ℤ, g 0 = 0 ∧ h 0 = 0 ∧
      pair (g ∘ x ∘ Sum.inl) (h ∘ x ∘ Sum.inr) ≠ 0 ∧
      (eval (arrow Sum.inl e) x = eval (arrow Sum.inr f) x →
        eval (arrow Sum.inl e) (pair (g ∘ x ∘ Sum.inl) (h ∘ x ∘ Sum.inr)) =
          eval (arrow Sum.inr f) (pair (g ∘ x ∘ Sum.inl) (h ∘ x ∘ Sum.inr))) := by
  by_cases active : eval (arrow Sum.inl e) x ≠ 0 ∧
      eval (arrow Sum.inr f) x ≠ 0
  · rw [arrow_eval, arrow_eval, gap, gap] at active
    obtain ⟨g, hg, u⟩ := rise active.1
    obtain ⟨h, hh, v⟩ := rise active.2
    let y := pair (g ∘ x ∘ Sum.inl) (h ∘ x ∘ Sum.inr)
    have a : eval (arrow Sum.inl e) y = 1 := by
      rw [arrow_eval, gap_map _ _ x g hg _ (fun _ => rfl), u]
    have b : eval (arrow Sum.inr f) y = 1 := by
      rw [arrow_eval, gap_map _ _ x h hh _ (fun _ => rfl), v]
    refine ⟨g, h, hg, hh, ?_, fun _ => a.trans b.symm⟩
    intro bad
    rw [show y = 0 from bad] at a
    simp [eval] at a
  obtain ⟨g, hg, gn⟩ := distinguish nz
  refine ⟨g, g, hg, hg, ?_, fun eq => ?_⟩
  · exact ne_of_eq_of_ne (funext fun i => by cases i <;> rfl) gn
  have z : eval (arrow Sum.inl e) x = 0 := by
    by_contra bad
    exact active ⟨bad, eq ▸ bad⟩
  exact (arrow_map _ _ x g hg _ (fun _ => rfl) z).trans
    (arrow_map _ _ x g hg _ (fun _ => rfl) (eq.symm.trans z)).symm

theorem crossing (e f : Ends) : Transfer (Cross e f) := by
  intro q x nx
  obtain ⟨g, h, hg, hh, nz, keep⟩ := choose_maps e f nx
  refine ⟨_, nz, ?_⟩
  rintro _ (⟨s, rfl⟩ | ⟨t, rfl⟩ | rfl) z
  · exact arrow_map _ _ x g hg _ (fun _ => rfl) z
  · exact arrow_map _ _ x h hh _ (fun _ => rfl) z
  rw [eval_sub, sub_eq_zero] at z ⊢
  exact keep z

end ConductorDescent.Interval.Basis
