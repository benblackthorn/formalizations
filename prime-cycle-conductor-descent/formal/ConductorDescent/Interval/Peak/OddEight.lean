module

public import ConductorDescent.Interval.Peak.EvenFour

/-!
# The two magnitudes must be in the ratio one to three
-/

public section

namespace ConductorDescent.Interval.Peak

open Finset
open scoped Classical

universe u

variable {G : Type u} [Group G] [Fintype G] {p : ℕ}

namespace Balanced

variable {a b : Fin 3 → ℤ} {x y z u v w c k : ℤ}

theorem double (f : Normal a x (x+c) c) (pos : 0 < c)
    (h : Rich (od x (x+c) c ++ od u v w)) : c = 2*|x| := by
  have nz {i : ℤ} (odd : Odd i) : i ≠ 0 := by obtain ⟨j,e⟩ := odd; omega
  have a₀ : 0 < |x| := abs_pos.mpr (nz f.first)
  have a₁ : 0 < |x+c| := abs_pos.mpr (nz f.second)
  have a₂ : 0 < |x-c| := abs_pos.mpr (nz (f.first.sub_even f.third))
  have t := h.eight rfl a₀ a₁ a₂ (by simp [od]) (by simp [od]) (by simp [od])
  simp only [abs_eq_max_neg] at a₀ t ⊢
  omega

theorem single (pos : 0 < k) (e : k = |x|) :
    (od x (x+2*k) (2*k)).count (3*k) = 1 := by
  rw [abs_eq_max_neg] at e
  have hx : x = k ∨ x = -k := by omega
  simp [od,List.count_cons,abs_eq_max_neg]
  rcases hx with rfl | eq
  · split_ifs <;> omega
  split_ifs <;> omega

/-- The other row supplies at least two of the long distances. -/
theorem twice_more (pos : 0 < k) (e : k = |x|)
    (h : Rich (od x (x+2*k) (2*k) ++ od u v w)) :
    2 ≤ (od u v w).count (3*k) := by
  have one := single pos e
  have mem := List.count_pos_iff.mp (show 0 < (od x (x+2*k) (2*k)).count (3*k) by omega)
  have l := h (by omega : 0 < 3*k) (List.mem_append_left _ mem)
  rw [List.count_append,one] at l
  omega

theorem no_square (f : Normal a x (x+2*k) (2*k)) (g : Normal b u (u+2*k) (2*k))
    (pos : 0 < k) (h : Rich (od x (x+2*k) (2*k) ++ od u (u+2*k) (2*k))) : False := by
  have e := double f (by omega) h
  have r := double g (by omega) h.flip
  have := twice_more pos (by omega : k = |x|) h
  have := single pos (by omega : k = |u|)
  omega

end Balanced

end ConductorDescent.Interval.Peak
