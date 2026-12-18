module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Intersections along nonsquare slopes

Count the ordered pairs from a single set which lie on each line
of a nonsquare slope. Each pair lies on one such line per slope.
-/

public section

namespace ConductorDescent.BinaryOverlap

/-- The fourteen nonsquares among the residues modulo twenty-nine. -/
@[expose]
def slopes : Finset (ZMod 29) := Finset.univ.filter fun r => r ^ 14 = -1

theorem slope_count : slopes.card = 14 := by decide

theorem slope_nonzero {r : ZMod 29} (hr : r ∈ slopes) : r ≠ 0 := by
  intro h
  rw [h] at hr
  exact (by decide : 0 ∉ slopes) hr

theorem sign_cases : ∀ a : ZMod 29, a ≠ 0 → a ^ 14 = 1 ∨ a ^ 14 = -1 := by decide

/-- The ordered pairs satisfying `x = ry + b`, with both coordinates in the set. -/
@[expose]
def line (S : Finset (ZMod 29)) (q : ZMod 29 × ZMod 29) :
    Finset (ZMod 29 × ZMod 29) :=
  (S ×ˢ S).filter fun p => p.1 - q.1 * p.2 = q.2

/-- The allowed parameters of the lines. -/
@[expose]
def parameters : Finset (ZMod 29 × ZMod 29) := slopes ×ˢ Finset.univ

theorem parameter_count : parameters.card = 14 * 29 := by
  rw [parameters, Finset.card_product, slope_count, Finset.card_univ, ZMod.card]

theorem line_total (S : Finset (ZMod 29)) :
    ∑ q ∈ parameters, (line S q).card = 14 * (S.card * S.card) := by
  rw [parameters, Finset.sum_product]
  have he (r : ZMod 29) : ∑ b, (line S (r, b)).card = S.card * S.card := by
    unfold line
    rw [Finset.sum_card_fiberwise_eq_card_filter (S ×ˢ S) Finset.univ
      (fun p => p.1 - r * p.2), Finset.filter_true_of_mem, Finset.card_product]
    exact fun _ _ => Finset.mem_univ _
  simp only [he, Finset.sum_const, slope_count, smul_eq_mul]

end ConductorDescent.BinaryOverlap
