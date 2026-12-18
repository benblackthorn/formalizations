module

public import ConductorDescent.Applications.FourAlgebra
import Mathlib.Tactic.Abel

/-!
# A linear equation from a missing difference

Write the four parts in order as A, B, C, D. The skews
of A with D and B with C vanish separately. If the digit
difference minus two has zero coefficient, B solves a circulant
equation determined just by A and D.
-/

public section

namespace ConductorDescent.FourBlocks

open Triples
open Progression (Coeffs)

/-- Difference of the two outer autocorrelations. -/
@[expose]
def kernel (A D : Coeffs) : Coeffs :=
  product (back D) D - product (back A) A

/-- The term known modulo an additive constant. -/
@[expose]
def source (A D : Coeffs) : Coeffs :=
  product (A + D) (product (back A) A)

/-- The missing inner mask avoids both outer masks and solves the equation. -/
@[expose]
def Solvable (A D : Part) : Prop :=
  ∃ (B : Part) (c : ZMod 5), (∀ t, t ∈ A ∨ t ∈ D → t ∉ B) ∧
    product (kernel (ink A) (ink D)) (ink B) = source (ink A) (ink D) - uniform c

variable {A B C D : Coeffs}

private theorem exchange (x y z : Coeffs) :
    product x (product y z) = product y (product x z) := by
  rw [← product_assoc, product_comm x y, product_assoc]

private theorem balance (hc : C = uniform 1 - (A + D) - B)
    (hb : product (back B) C = product (back C) B) :
    product (back B) (A + D) = product (back (A + D)) B := by
  have ht : back C = uniform 1 - back (A + D) - back B := by rw [hc]; rfl
  rw [ht, hc, product_sub, product_sub, product_uniform, back_sum,
    product_comm (_ - _) B, product_sub, product_sub, product_uniform,
    product_comm B (back (A + D)), product_comm B (back B)] at hb
  exact sub_right_inj.mp (sub_left_inj.mp hb)

private theorem directed (hc : C = uniform 1 - (A + D) - B)
    (ha : product (back A) D = product (back D) A)
    (h : product (back A) C + product (back B) D + product (back D) A = 0) :
    product (back B) D - product (back A) B =
      product (back A) A - uniform ((∑ i, back A i) * 1) := by
  rw [hc, product_sub, product_sub, product_uniform, product_add, ha] at h
  rw [← sub_eq_zero, ← h]
  abel

private theorem distribute (h : product (back B) (A + D) = product (back (A + D)) B) :
    product (A + D) (product (back B) D - product (back A) B) =
      product (kernel A D) B := by
  have ht : back (A + D) = back A + back D := rfl
  rw [product_sub, product_comm (back B) D, exchange, product_comm (A + D) (back B),
    h, ht, product_comm (_ + _) B, exchange D B, product_add D, product_comm D (back A),
    product_comm (back A) B, exchange (A + D) B, product_comm (A + D) (back A),
    product_add (back A), ← product_sub, add_comm (product (back A) A),
    add_sub_add_left_eq_sub, product_comm D (back D),
    product_comm B]
  rfl

theorem equation (hc : C = uniform 1 - (A + D) - B)
    (ha : product (back A) D = product (back D) A)
    (hb : product (back B) C = product (back C) B)
    (h : product (back A) C + product (back B) D + product (back D) A = 0) :
    ∃ c, product (kernel A D) B = source A D - uniform c := by
  rw [← distribute (balance hc hb), directed hc ha h, product_sub, product_uniform]
  exact ⟨_, rfl⟩

end ConductorDescent.FourBlocks
