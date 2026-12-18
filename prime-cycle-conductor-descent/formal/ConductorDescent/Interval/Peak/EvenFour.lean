module

public import ConductorDescent.Interval.Peak.Frequencies

/-!
# Three copies of an even difference force a parallelogram
-/

public section

namespace ConductorDescent.Interval.Peak

open Finset
open scoped Classical

universe u

variable {G : Type u} [Group G] [Fintype G] {p : ℕ}

namespace Balanced

variable {a b : Fin 3 → ℤ} {x y z u v w c : ℤ}

/-- The triple consists of two equal odd heights and one zero, in some order. -/
@[expose] def Flat (a : Fin 3 → ℤ) := ∃ x, Odd x ∧ MatchesTriple a ![x,x,0]

/-- Both even distances on the first side equal a positive c.
On the second side at least one equals c and the other is zero or c. -/
@[expose] def Twice (x y z u v w c : ℤ) :=
  0 < c ∧ z = c ∧ y = x+c ∧
    ((w = c ∧ v = u) ∨ (w = 0 ∧ v = u+c) ∨ (w = c ∧ v = u+c))

private theorem hit (h : Rich (ev x y z ++ ev u v w))
    (f : Normal a x y z) (g : Normal b u v w)
    (pos : 0 < c) (mem : c ∈ ev x y z ++ ev u v w) :
    Twice x y z u v w c ∨ Twice u v w x y z c := by
  have m := h pos mem
  have uni {d : ℤ} (hd : 0 ≤ d) (e : d ∈ ev x y z ++ ev u v w) : d = 0 ∨ d = c :=
    (eq_or_lt_of_le hd).imp Eq.symm (fun h' => h.four rfl h' pos e mem)
  have u₁ := uni f.nonneg (by simp [ev])
  have u₂ := uni (sub_nonneg.mpr f.ordered) (by simp [ev])
  have u₃ := uni g.nonneg (by simp [ev])
  have u₄ := uni (sub_nonneg.mpr g.ordered) (by simp [ev])
  simp [ev,List.count_cons] at m
  unfold Twice
  split_ifs at m <;> omega

theorem even_four (h : Rich (ev x y z ++ ev u v w))
    (f : Normal a x y z) (g : Normal b u v w) :
    (Flat a ∧ Flat b) ∨ ∃ c, Twice x y z u v w c ∨ Twice u v w x y z c := by
  by_cases m : ∃ c, 0 < c ∧ c ∈ ev x y z ++ ev u v w
  · obtain ⟨c,pos,mem⟩ := m
    exact .inr ⟨c,hit h f g pos mem⟩
  have eq {d : ℤ} (hd : 0 ≤ d) (e : d ∈ ev x y z ++ ev u v w) : d = 0 := by
    exact le_antisymm (le_of_not_gt (fun g => m ⟨d,g,e⟩)) hd
  have e₁ := eq f.nonneg (by simp [ev])
  have e₂ := sub_eq_zero.mp (eq (sub_nonneg.mpr f.ordered) (by simp [ev]))
  have e₃ := eq g.nonneg (by simp [ev])
  have e₄ := sub_eq_zero.mp (eq (sub_nonneg.mpr g.ordered) (by simp [ev]))
  subst y z v w
  exact .inl ⟨⟨x,f.first,f.fits⟩,⟨u,g.first,g.fits⟩⟩

end Balanced

end ConductorDescent.Interval.Peak
