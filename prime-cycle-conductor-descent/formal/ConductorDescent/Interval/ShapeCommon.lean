module

public import ConductorDescent.Interval.ShapeForms

/-!
# The remaining partner after a pair in the first row

Once two slots of the first row are paired, its last slot must
be matched across the rows. The two remaining slots are partners.
-/

public section

namespace ConductorDescent.Interval.Shape

universe u v

open Boundary Finset Labels Motion ConductorDescent.Interval.Basis
open scoped Classical

variable {k : ℕ} {a b : Fin 3 → Label k}

theorem third_across (h : Paired (pair a b)) (same : Same (a 0) (a 1)) :
    ∃ i, Same (b i) (a 2) := by
  obtain ⟨i | i, ne, eq⟩ := h.partner (.inl 2)
  · have no : ¬ Same (a 0) (a 2) := fun e =>
      absurd (h.two (i := .inl 0) (j := .inl 1) (t := .inl 2) (by decide) same e)
        (by decide)
    rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl | rfl | rfl
    · exact (no eq.symm).elim
    · exact (no (same.trans eq.symm)).elim
    exact (ne rfl).elim
  exact ⟨i, eq.symm⟩

theorem across_three (h : Paired (pair a b)) (same : Same (a 0) (a 1))
    (shared : b 2 = a 2) : Three (a 0) (a 2) (b 0) := by
  refine ⟨(h (.inl 0)).1, (h (.inl 2)).1, (h (.inr 0)).1, fun e => ?_,
    fun e => ?_, fun e => ?_⟩
  · exact absurd (h.two (i := .inl 0) (j := .inl 1) (t := .inl 2)
      (by decide) same e) (by decide)
  · exact absurd (h.two (i := .inl 0) (j := .inl 1) (t := .inr 0)
      (by decide) same e) (by decide)
  exact absurd (h.two (i := .inl 2) (j := .inr 2) (t := .inr 0)
    (by decide) (.inl shared.symm) e) (by decide)

theorem remaining (h : Paired (pair a b)) (same : Same (a 0) (a 1))
    (shared : b 2 = a 2) : Same (b 0) (b 1) := by
  have three := across_three h same shared
  obtain ⟨i | i, ne, eq⟩ := h.partner (.inr 0)
  · rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl | rfl | rfl
    · exact (three.xz eq.symm).elim
    · exact (three.xz (same.trans eq.symm)).elim
    exact (three.yz eq.symm).elim
  rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl | rfl | rfl
  · exact (ne rfl).elim
  · exact eq
  exact (three.yz (Same.trans (y := b 2) (.inl shared.symm) eq.symm)).elim

end ConductorDescent.Interval.Shape
