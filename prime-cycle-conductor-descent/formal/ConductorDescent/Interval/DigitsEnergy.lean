module

public import ConductorDescent.Interval.DigitsDiagram

/-!
# Energy when every grade is a single slot

Every exponent of a row then occurs at most once. Comparing
the identity entries of the two projected tests fixes the
sum of squares of all grade populations.
-/

public section

namespace ConductorDescent.Interval.Digits

universe u v

open Boundary Finset
open scoped Classical

variable {A B : Grid} {D E : Strip} {m : Fin 7 → ℕ} {p : Shape}

theorem Frame.total (f : Frame 9 m A D) (y : Nine.Three) : (∑ j, A y j) = 9 := by
  rw [← digits.sum_comp, Fintype.sum_prod_type, ← f.size y]
  exact sum_congr rfl (fun d _ => (f.fold y d).symm)

theorem Frame.energy (f : Frame 9 m A D) (one : ∀ i, m i ≤ 1) :
    mass A 1 0 = 27 := by
  have bound (y : Nine.Three) (j : Fin 49) : A y j ≤ 1 := by
    have l := single_le_sum (s := univ) (f := fun z => A z j)
      (fun _ _ => Nat.zero_le _) (mem_univ y)
    have e := f.full j
    have := one (grade j)
    omega
  have sq (y j) : A y j * A y j = A y j := by
    rcases show A y j = 0 ∨ A y j = 1 by have := bound y j; omega with h | h <;> simp [h]
  rw [mass, sum_comm]
  simp only [mul_one, sub_zero, sq, f.total, Nine.three_sum]

theorem Diagram.energy (h : Diagram A B D E p)
    (a : ∀ i, counts p.1 1 i ≤ 1) (b : ∀ i, counts p.2 1 i ≤ 1) :
    mass D 1 0 + mass E 1 0 = 150 := by
  obtain ⟨m, full, low⟩ := h.projected
  have l := full 1 0
  have r := low 1 0
  simp only [h.left.energy a, h.right.energy b, show grade 0 = 0 from rfl,
    ite_true, true_and] at l r
  omega

theorem Diagram.residue (h : Diagram A B D E p) (y : Nine.Three) {d : Fin 7} (ne : d ≠ 0) :
    (mass D y d + mass E y d) % 7 = 0 := by
  obtain ⟨m, _, low⟩ := h.projected
  have eq := low y d
  simp only [ne, and_false, ite_false, add_zero] at eq
  rw [eq]
  exact Nat.mul_mod_left _ _

end ConductorDescent.Interval.Digits
