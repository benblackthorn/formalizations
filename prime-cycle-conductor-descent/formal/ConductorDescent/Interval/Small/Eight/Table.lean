module

public import ConductorDescent.Interval.Small.Eight.Kernel

/-!
# Two bits for each quotient point
-/

public section

namespace ConductorDescent.Interval.Small.EightSites

open Finset
open scoped Classical

universe u v

variable {G : Type u} [Group G] [Fintype G] {Q : Type v} [CommGroup Q] [Fintype Q]

/-- Bit coordinates for an order-four quotient and the actions of two generators. -/
structure Table (Q : Type v) [CommGroup Q] where
  /-- True for the cyclic quotient and false for the Klein four group. -/
  cyc : Bool
  /-- Bijection identifying the pair of false bits with the identity of Q. -/
  e : (Bool × Bool) ≃ Q
  /-- The involution that flips just the second bit. -/
  a : Q
  /-- The first-bit shift, whose square is a in the cyclic case and one otherwise. -/
  b : Q
  base : e (false,false) = 1
  left : a ≠ 1
  right : b ≠ 1
  up : ∀ x y, e (x,y) * a = e (x,!y)
  next : ∀ x y, e (x,y) * b = e (!x,y ^^ (cyc && x))
  step : b * b = if cyc then a else 1

theorem table (n : Fintype.card Q = 4) : Nonempty (Table Q) := by
  obtain ⟨a,b,c,h⟩ := Dyadic.points n
  let f : Bool × Bool → Q := fun (x,y) =>
    if x then (if y then a*b else b) else (if y then a else 1)
  have sur : Function.Surjective f := by
    intro q
    have hit := h.sum (fun t => if t = q then 1 else 0)
    rw [sum_ite_eq', ite_eq_left (mem_univ q)] at hit
    by_cases h0 : 1 = q
    · exact ⟨(false,false),h0⟩
    by_cases h1 : a = q
    · exact ⟨(false,true),h1⟩
    by_cases h2 : b = q
    · exact ⟨(true,false),h2⟩
    exact ⟨(true,true),by change a*b = q; by_contra miss; simp [h0,h1,h2,miss] at hit⟩
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨sur,by rw [Fintype.card_prod, Fintype.card_bool,n]⟩)
  refine ⟨⟨c,e,a,b,rfl,h.left,h.right,?_,?_,h.step⟩⟩
  · intro x y
    cases x <;> cases y <;> simp [e,f,h.square,mul_comm b]
    rw [mul_right_comm, h.square, one_mul]
  intro x y
  cases x <;> cases y <;> cases c <;> simp [e,f,mul_assoc,h.step,h.square]

end ConductorDescent.Interval.Small.EightSites
