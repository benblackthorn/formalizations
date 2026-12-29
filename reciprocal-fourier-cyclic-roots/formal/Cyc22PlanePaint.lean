module

public import Cyc22PlanePalette
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Roots

/-! Exactly five assigned labels per sign, with one hole and no multiple assignment. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

open Polynomial

/-- The labels at which the displaced quintic takes the prescribed value. -/
@[expose] def paint (h s : F) : Keys := Finset.univ.filter fun x => (x - h) ^ 5 = s

theorem color {x h s : F} : x ∈ paint h s ↔ (x - h) ^ 5 = s := by
  simp only [paint, Finset.mem_filter, Finset.mem_univ, true_and]

theorem paint_le (h s : F) : (paint h s).card ≤ 5 := by
  have he : ((X - C h) ^ 5 - C s).natDegree = 5 := by
    have hi : ((X - C h) ^ 5).natDegree = 5 := by
      rw [natDegree_pow, natDegree_X_sub_C, mul_one]
    have e : (C s).natDegree < ((X - C h) ^ 5).natDegree := by
      rw [hi, natDegree_C]
      decide
    exact (natDegree_sub_eq_left_of_natDegree_lt e).trans hi
  by_contra hn
  have hz : (X - C h) ^ 5 - C s = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (paint h s)
    · intro x hx
      simp only [eval_sub, eval_pow, eval_X, eval_C, color.mp hx, sub_self]
    · omega
  rw [hz, natDegree_zero] at he
  omega

theorem sign_ne {s : F} (e : s = 1 ∨ s = -1) : s ≠ 0 ∧ -s ≠ s := by
  rcases e with rfl | rfl <;> decide

theorem union_hole (h : F) {s : F} (e : s = 1 ∨ s = -1) :
    paint h (-s) ∪ paint h s = ({h} : Keys)ᶜ := by
  ext x
  rw [Finset.mem_union, color, color, Finset.mem_compl, Finset.mem_singleton]
  constructor
  · intro r z
    rw [z, sub_self, zero_pow (by decide : 5 ≠ 0)] at r
    have sn := (sign_ne e).1
    rcases r with a | a
    · exact (neg_ne_zero.mpr sn) a.symm
    · exact sn a.symm
  · intro z
    have u : s ^ 2 = 1 := by rcases e with rfl | rfl <;> decide
    have a : ((x - h) ^ 5 + s) * ((x - h) ^ 5 - s) = 0 := by
      calc
        _ = ((x - h) ^ 5) ^ 2 - s ^ 2 := by ring
        _ = 0 := by rw [square_fifth z, u, sub_self]
    exact (mul_eq_zero.mp a).imp eq_neg_of_add_eq_zero_left sub_eq_zero.mp

theorem paint_sizes (h : F) {s : F} (e : s = 1 ∨ s = -1) :
    (paint h (-s)).card = 5 ∧ (paint h s).card = 5 := by
  have l := Finset.card_union_le (paint h (-s)) (paint h s)
  rw [union_hole h e, Finset.card_compl, ZMod.card, Finset.card_singleton] at l
  have a := paint_le h (-s)
  have b := paint_le h s
  omega

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane
