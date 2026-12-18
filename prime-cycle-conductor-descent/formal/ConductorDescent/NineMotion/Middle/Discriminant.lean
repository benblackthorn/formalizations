module

public import ConductorDescent.NineMotion.Middle.Form
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# A necessary square in a finite ring

Let x and y be the two autocorrelations and let l and m
be the two directed cross terms, all evaluated at the same
character. Then l m = x y. Eliminating y shows that the
square of x+l+m depends only on x and on the two directions
of the score.
-/

public section

namespace ConductorDescent.NineMotion.Middle.Square

open Finset

variable {p : ℕ}

/-- A time character in the residue ring when w^29 = 1. -/
@[expose] def phase (w : ZMod p) (j t : Site) : ZMod p := w ^ (j*t).val

/-- Sum the phases over all 29 sites with the prescribed integer weights. -/
@[expose] def value (w : ZMod p) (j : Site) (f : Weights) :=
  ∑ t, (f t : ZMod p) * phase w j t

/-- Sum the phases over the sites in one mask. -/
def part (w : ZMod p) (j : Site) (A : Mask) := ∑ t ∈ A, phase w j t

private theorem multiply {w : ZMod p} (h : w^29 = 1) (j x y : Site) :
    phase w j (x-y) = phase w j x * phase w (-j) y := by
  rw [phase,phase,phase,mul_sub,sub_eq_add_neg,neg_mul,ZMod.val_add,← pow_eq_pow_mod _ h,pow_add]

private theorem product {w : ZMod p} (h : w^29 = 1) (j : Site) (A B : Mask) :
    value w j (fun t => differenceCount A B t) = part w j A * part w (-j) B := by
  rw [value]
  simp only [Int.cast_natCast,differences,multiply h,part,sum_mul,mul_sum]
  exact sum_comm

private theorem row {w : ZMod p} (h : w^29 = 1) (j : Site) (A B : Mask) :
    value w j (score A B) = part w j A * part w (-j) A + part w j B * part w (-j) B +
      part w j A * part w (-j) B := by
  rw [← product h j A A,← product h j B B,← product h j A B]
  simp only [value,score,Int.cast_add,add_mul,sum_add_distrib]

/-- The square test at one frequency. -/
@[expose] def necessary (x a b : ZMod p) := 2*x*(a+b) - 3*x^2 + (a-b)^2

theorem square {w : ZMod p} (h : w^29 = 1) (j : Site) (A B : Mask) :
    ∃ r : ZMod p, necessary (value w j (fun t => differenceCount A A t))
      (value w j (score A B)) (value w (-j) (score A B)) = r^2 := by
  refine ⟨part w j A * part w (-j) A + part w j A * part w (-j) B +
    part w (-j) A * part w j B,?_⟩
  rw [necessary,product h, row h,row h,neg_neg]
  ring

end ConductorDescent.NineMotion.Middle.Square
