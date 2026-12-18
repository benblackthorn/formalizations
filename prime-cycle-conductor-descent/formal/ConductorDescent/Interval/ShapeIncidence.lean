module

public import ConductorDescent.Interval.ShapeTurn

/-!
# Incidence tests under a change of one row

A chain of two consecutive incidences reverses as a chain. Incidences
using two slots other than the mark retain that property.
-/

public section

namespace ConductorDescent.Interval.Shape

universe u v

open Boundary Finset Labels Motion ConductorDescent.Interval.Basis
open scoped Classical

variable {k : ℕ} {a b : Fin 3 → Label k} {σ : Equiv.Perm (Fin 3)} {s : Bool}

theorem single_left {i j} (h : Isolated (turn σ s a) b i j) :
    Isolated a b (firstEnd σ s i j) (firstEnd σ s j i) := by
  obtain ⟨nz, unique, other⟩ := h
  rw [turned_gap] at nz
  refine ⟨nz, ?_, ?_⟩
  · intro l m h
    obtain ⟨u, v, rfl, rfl⟩ := ends_onto σ s l m
    rw [← turned_gap, ← turned_gap] at h
    obtain ⟨rfl, rfl⟩ := unique u v h
    exact ⟨rfl, rfl⟩
  intro l m
  rw [← turned_gap]
  exact other l m

theorem missing {d : Label k} (h : ∀ i j, gap (turn σ s a) i j ≠ d) :
    ∀ i j, gap a i j ≠ d := by
  intro i j
  obtain ⟨l, m, rfl, rfl⟩ := ends_onto σ s i j
  rw [← turned_gap]
  exact h l m

theorem mapped {d : Label k} {i j : Fin 3}
    (h : ∀ l m, gap (turn σ s a) l m = d → l = some i ∧ m = some j) :
    ∀ l m, gap a l m = d → l = some (if s then σ j else σ i) ∧
      m = some (if s then σ i else σ j) := by
  intro l m e
  obtain ⟨u, v, rfl, rfl⟩ := ends_onto σ s l m
  rw [← turned_gap] at e
  obtain ⟨rfl, rfl⟩ := h _ _ e
  cases s <;> simp [firstEnd]

theorem chain_left {i j t} (h : Chain (turn σ s a) b i j t) :
    Chain a b (if s then σ t else σ i) (σ j) (if s then σ i else σ t) := by
  obtain ⟨nz, eq, all, none⟩ := h
  let d := turn σ s a i - turn σ s a j
  have first : a (if s then σ t else σ i) - a (σ j) = d := by
    cases s
    · rfl
    rw [← show turn σ true a j - turn σ true a t = d from eq]
    exact (turned_gap σ true a (some j) (some t)).symm
  have second : a (σ j) - a (if s then σ i else σ t) = d := by
    cases s
    · exact eq
    exact (turned_gap σ true a (some i) (some j)).symm
  unfold Chain
  rw [first]
  refine ⟨nz, second, ?_, none⟩
  intro l m e
  obtain ⟨u, v, rfl, rfl⟩ := ends_onto σ s l m
  rw [← turned_gap] at e
  rcases all _ _ e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases s <;> simp [firstEnd]

end ConductorDescent.Interval.Shape
