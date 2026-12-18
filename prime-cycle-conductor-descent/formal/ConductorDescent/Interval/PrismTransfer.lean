module

public import ConductorDescent.Interval.PrismSupport

/-!
# Elimination of one unknown power at a time

No division is used, so the norm transfer identity
holds even when a multiplier is a zero divisor.
-/

public section

namespace ConductorDescent.Interval.Prism

universe u v

open Finset Digits

/-- The direct and reverse values at one frequency. -/
@[expose]
noncomputable def entry (A : Grid) (i j : Fin 7) : R × R :=
  (direct A i j, reverse A i j)

/-- Product of the two values. -/
@[expose]
def power (v : R × R) : R := v.1 * v.2

/-- Coefficient and right hand side of the transferred power equation. -/
@[expose]
def weights (a b : R × R) : R × R :=
  let t := power a + power b
  (t, (56-t) * power b)

private theorem transfer {a b x y : R × R}
    (s : power a + power b + (power x + power y) = 56)
    (l : a.1*x.2 + b.1*y.2 = 0) (r : x.1*a.2 + y.1*b.2 = 0) :
    (weights a b).1 * power x = (weights a b).2 := by
  have q : power a * power x = power b * power y := by
    unfold power
    calc
      _ = (a.1*x.2)*(x.1*a.2) := by ring
      _ = (-(b.1*y.2))*(-(y.1*b.2)) := by
        rw [eq_neg_of_add_eq_zero_left l, eq_neg_of_add_eq_zero_left r]
      _ = _ := by ring
  simp only [weights, ← s, add_sub_cancel_left, add_mul, q]
  ring

variable {A B : Grid} {D E : Strip} {p : Shape}

theorem linked (h : Diagram A B D E p)
    (a : Sparse (counts p.1 1)) (b : Sparse (counts p.2 1))
    (j : Fin 7) (ne : j ≠ 0) :
    direct A 1 j * reverse A 0 j + direct B 1 j * reverse B 0 j = 0 ∧
    direct A 0 j * reverse A 1 j + direct B 0 j * reverse B 1 j = 0 ∧
    power (entry A 0 j) + power (entry B 0 j) +
      (power (entry A 1 j) + power (entry B 1 j)) = 56 := by
  have l := pooled h 1 j ne
  rw [up h.left a, up h.right b, ite_eq_right (by decide)] at l
  have r := congrArg (chi j 1 * ·) (pooled h 6 j ne)
  simp only [mul_add, down h.left a, down h.right b,
    ite_eq_right (by decide : (6 : Fin 7) ≠ 0), mul_zero] at r
  have s := pooled h 0 j ne
  rw [same h.left a, same h.right b, ite_eq_left rfl, add_add_add_comm] at s
  exact ⟨l,r,s⟩

theorem weights_eq (h : Diagram A B D E p)
    (a : Sparse (counts p.1 1)) (b : Sparse (counts p.2 1))
    (i j : Fin 7) (ii : i = 0 ∨ i = 1) (ne : j ≠ 0) :
    let w := weights (entry A i j) (entry B i j)
    w.1 * power (entry A (1-i) j) = w.2 := by
  obtain ⟨l,r,s⟩ := linked h a b j ne
  rcases ii with rfl | rfl
  · exact transfer (a := entry A 0 j) (b := entry B 0 j)
      (x := entry A 1 j) (y := entry B 1 j) s r l
  rw [add_comm] at s
  exact transfer (a := entry A 1 j) (b := entry B 1 j)
    (x := entry A 0 j) (y := entry B 0 j) s l r

end ConductorDescent.Interval.Prism
