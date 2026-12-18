module

public import ConductorDescent.Interval.NineteenDistance

/-!
# Summing the consecutive difference tests

Each shift of time permutes the sites. In the three-step test
an adjacent sum occurs twice, once as the first pair and once
as the second.
-/

public section

namespace ConductorDescent.Interval.Nineteen

open Finset
open scoped Classical

universe u

variable {G : Type u} [Fintype G] [Group G] {e f : G → Fin 5} {t s : G} {i j d : Fin 5}

omit [Fintype G] in
private theorem add_word (e : G → Fin 5) (s t x : G) :
    differenceWord e (s*t) x = differenceWord e s x + differenceWord e t (x*s) := by
  rw [differenceWord,differenceWord,differenceWord,mul_assoc,sub_add_sub_cancel]

private def weight (w : Fin 5 → ℕ) (e : G → Fin 5) (t : G) :=
  ∑ x, w (differenceWord e t x)

private theorem shifted (w : Fin 5 → ℕ) (e : G → Fin 5) (s t : G) :
    ∑ x, w (differenceWord e t (x*s)) = weight w e t :=
  Equiv.sum_comp (Equiv.mulRight s) (fun x => w (differenceWord e t x))

private theorem two (e : G → Fin 5) (t : G) :
    weight second e (t^2) ≤ 2 * weight first e t := by
  have point (x : G) :
      second (differenceWord e (t^2) x) ≤
        first (differenceWord e t x) + first (differenceWord e t (x*t)) := by
    rw [sq,add_word]
    exact two_steps _ _
  have bound := sum_le_sum (s := univ) (fun x _ => point x)
  rw [sum_add_distrib,shifted] at bound
  rw [two_mul]
  exact bound

private theorem three (e : G → Fin 5) (t : G) :
    weight third e (t^3) ≤ 3 * weight first e t + 2 * weight charge e (t^2) := by
  have point (x : G) :
      third (differenceWord e (t^3) x) ≤
        first (differenceWord e t x) + first (differenceWord e t (x*t)) +
        first (differenceWord e t (x*t^2)) +
        charge (differenceWord e (t^2) x) + charge (differenceWord e (t^2) (x*t)) := by
    rw [pow_succ,add_word,sq,add_word,add_word e t t (x*t),← mul_assoc x t t]
    exact three_steps _ _ _
  have bound := sum_le_sum (s := univ) (fun x _ => point x)
  simp only [sum_add_distrib,shifted] at bound
  unfold weight at *
  omega

private theorem split_cost (w : Fin 5 → ℕ) (e f : G → Fin 5) (t : G) :
    cost w (tally e f t) = weight w e t + weight w f t := by
  simpa only [cost,weight,smul_eq_mul] using tally_sum e f t w

theorem costs (e f : G → Fin 5) (t : G) :
    cost second (tally e f (t^2)) ≤ 2 * cost first (tally e f t) ∧
    cost third (tally e f (t^3)) ≤ 3 * cost first (tally e f t) + 4 * tally e f (t^2) 1 := by
  have eq := split_cost charge e f (t^2)
  rw [charge_cost] at eq
  simp only [split_cost]
  have := two e t
  have := two f t
  have := three e t
  have := three f t
  omega

end ConductorDescent.Interval.Nineteen
