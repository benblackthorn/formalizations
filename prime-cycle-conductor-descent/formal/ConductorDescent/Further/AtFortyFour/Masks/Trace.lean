module

public import ConductorDescent.Further.AtFortyFour.Masks.Residues

/-!
# Recovering the vanishing intersections

The three-power orbit of a frequency has five elements. Taking its
trace turns vanishing of a transform into the six-set test at every site.
-/

public section

namespace ConductorDescent.FortyFour

open Finset

/-- A word on the eleven-cycle with coefficients in the field of three elements. -/
abbrev Word := J → ZMod 3

/-- Sum the word against the given wave after embedding its coefficients in the larger field. -/
@[expose]
noncomputable def transform (w : J → E) (x : Word) : E :=
  ∑ i, embed (x i) * w i

/-- Sum over the translate of the six-set centred at `j`, counting intersections modulo three
for an indicator. -/
@[expose]
def test (x : Word) (j : J) : ZMod 3 :=
  ∑ i ∈ six, x (j + i)

/-- Reflect the word by negating the eleven-cycle position. -/
@[expose]
def flip (x : Word) (j : J) : ZMod 3 := x (-j)

theorem transform_flip (w : Frequency) (x : Word) :
    transform w.wave (flip x) = transform w.reflect.wave x := by
  apply Eq.trans (Equiv.sum_comp (Equiv.neg J)
    (fun i => embed (flip x i) * w.wave i)).symm
  simp [transform, flip, Frequency.reflect]

theorem transform_add (w : J → E) (x y : Word) :
    transform w (x+y) = transform w x + transform w y := by
  simp only [transform, Pi.add_apply, map_add, add_mul, sum_add_distrib]

theorem transform_sub (w : J → E) (x y : Word) :
    transform w (x-y) = transform w x - transform w y := by
  simp only [transform, Pi.sub_apply, map_sub, sub_mul, sum_sub_distrib]

namespace Frequency

private theorem cube (w : Frequency) (i : J) : w.wave i ^ 3 = w.wave (3*i) := by
  rw [show (3 : J) = 1+1+1 by decide, add_mul, add_mul, one_mul, w.add, w.add, pow_succ, sq]

private theorem orbit (w : Frequency) (x : Word) (h : transform w.wave x = 0)
    (k : ℕ) : ∑ t, embed (x t) * w.wave (3^k*t) = 0 := by
  induction k with
  | zero => simpa only [transform, pow_zero, one_mul] using h
  | succ k ih =>
    have s := congrArg (frobenius E 3) ih
    rw [map_zero, map_sum] at s
    simp only [map_mul, frobenius_def, ← map_pow, ZMod.pow_card, w.cube] at s
    simpa only [pow_succ', mul_assoc] using s

private theorem shifted (w : Frequency) (x : Word) (h : transform w.wave x = 0)
    (j a : J) (ha : a ∈ residues) : ∑ t, embed (x (j+t)) * w.wave (a*t) = 0 := by
  have cover : ∀ i ∈ residues, ∃ k : Fin 5, i = 3^k.val := by decide +kernel
  obtain ⟨k, rfl⟩ := cover a ha
  have s := Equiv.sum_comp (Equiv.addLeft j)
    (fun t => embed (x t) * w.wave (3^k.val*t))
  rw [w.orbit x h] at s
  apply (mul_right_cancel₀ (show w.wave (3^k.val*j) ≠ 0 from fun hz => by
    have eq := w.add (3^k.val*j) (-(3^k.val*j))
    rw [add_neg_cancel, w.zero, hz, zero_mul] at eq
    exact one_ne_zero eq))
  rw [zero_mul, sum_mul]
  simpa only [Equiv.coe_addLeft, mul_add, add_mul, w.add, mul_left_comm,
    mul_comm, mul_assoc] using s

theorem vanishes (w : Frequency) (hw : w.Kills) (x : Word)
    (h : transform w.wave x = 0) : test x = 0 := by
  funext j
  have s := sum_eq_zero (s := residues) (w.shifted x h j)
  rw [sum_comm] at s
  simp only [← mul_sum, w.trace hw, mul_ite, mul_neg, mul_one, mul_zero,
    ← sum_filter, filter_mem_eq_inter, univ_inter, sum_neg_distrib, neg_eq_zero] at s
  apply embed.injective
  rw [test, map_sum, s, Pi.zero_apply, map_zero]

end Frequency

end ConductorDescent.FortyFour
