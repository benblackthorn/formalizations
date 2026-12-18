module

public import ConductorDescent.Interval.Peak.Bundle
import Mathlib.Tactic.FinCases

/-!
# The other side of the exceptional distance
-/

public section

namespace ConductorDescent.Interval.Peak

open Finset
open scoped Classical

universe u

variable {G : Type u} [Group G] [Fintype G] {p : ℕ}

open Boundary

namespace Balanced

variable {a b : Fin 3 → ℤ} {x y z u v w k d : ℤ}

private theorem odd_target (f : Normal a u u (2*k)) (pos : 0 < k)
    (m : 2 ≤ (od u u (2*k)).count (3*k)) : Bundle a k := by
  apply Bundle.transfer _ f.fits
  have e : |u| = 3*k ∨ |u-2*k| = 3*k := by
    by_contra! h
    simp [od,h.1,h.2] at m
  have odd := f.first
  have notodd := Int.not_odd_iff_even.mpr f.third
  rw [abs_eq_max_neg,abs_eq_max_neg] at e
  rcases e with e|e
  · refine ⟨-u,none,by omega,.inl ?_⟩
    intro j l
    fin_cases j <;> fin_cases l <;> simp [gap,odd,notodd] <;> omega
  refine ⟨2*k-u,some 2,by omega,.inl ?_⟩
  intro j l
  fin_cases j <;> fin_cases l <;> simp [gap,odd,notodd] <;> omega

private theorem even_target (f : Normal a u (u+2*k) 0) (pos : 0 < k)
    (m : 2 ≤ (od u (u+2*k) 0).count (3*k)) : Bundle a k := by
  apply Bundle.transfer _ f.fits
  have e : |u| = 3*k ∨ |u+2*k| = 3*k := by
    by_contra! h
    simp [od,h.1,h.2] at m
  have odd := f.first
  have odd' := f.second
  rw [abs_eq_max_neg,abs_eq_max_neg] at e
  rcases e with e|e
  · refine ⟨u,some 0,by omega,.inr ⟨by decide,?_⟩⟩
    intro j l
    fin_cases j <;> fin_cases l <;> simp [gap,odd,odd'] <;> omega
  refine ⟨u+2*k,some 1,by omega,.inr ⟨by decide,?_⟩⟩
  intro j l
  fin_cases j <;> fin_cases l <;> simp [gap,odd,odd'] <;> omega

theorem arrangement (f : Normal a x y z) (g : Normal b u v w)
    (t : Twice x y z u v w d) (h : Rich (od x y z ++ od u v w)) :
    ∃ k, 0 < k ∧ Bundle b k ∧ ∀ j, j = 3*k ∨ j = -(3*k) → (edges a j).card = 1 := by
  obtain ⟨pos,rfl,rfl,kinds⟩ := t
  have eq := double f pos h
  rw [eq] at pos h kinds f
  refine ⟨|x|,by omega,?_,fun _ sign => one_edge f (by omega) rfl sign⟩
  have more := twice_more (by omega) rfl h
  rcases kinds with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact odd_target g (by omega) more
  · exact even_target g (by omega) more
  exact False.elim (no_square f g (by omega) h)

end Balanced

end ConductorDescent.Interval.Peak
