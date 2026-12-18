module

public import ConductorDescent.NineMotion.Middle.Skew
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Total mass of the interior profile

At most one of the two site counts in a row misses a point.
Thus a one-pentagon pair contributes 61 or 75 to the score,
and a one-against-two pair contributes 151, 156 or 175.
-/

public section

namespace ConductorDescent.NineMotion.Middle

open Finset ThinProducts

/-- The two row sizes, counted together. -/
@[expose] def size (S T : Mask) : ℤ := (S.card : ℤ) + T.card

theorem diagonal {S T : Mask} (h : Disjoint S T) : score S T 0 = size S T := by
  simp only [score, size, column_count, sub_zero, filter_mem_eq_inter, inter_self,
    show S ∩ T = ∅ from disjoint_iff_inter_eq_empty.mp h, card_empty, Nat.cast_zero, add_zero]

theorem score_total (S T : Mask) :
    (∑ d, score S T d) =
      (S.card : ℤ)^2 + T.card^2 + (S.card : ℤ) * T.card := by
  have h (U V : Mask) :
      (∑ d, (differenceCount U V d : ℤ)) = (U.card : ℤ) * V.card := by
    simpa only [mul_one, sum_const, nsmul_eq_mul] using differences U V (fun _ => (1:ℤ))
  rw [show (∑ d, score S T d) =
      ∑ d, ((differenceCount S S d : ℤ) + differenceCount T T d + differenceCount S T d)
        from rfl, sum_add_distrib, sum_add_distrib, h, h, h, sq, sq]

variable {S T U V : Mask} {p q : ℕ}

private theorem pair (h : ProductSize S T 1 1) :
    (size S T = 9 ∧ (∑ d, score S T d) = 61) ∨
    (size S T = 10 ∧ (∑ d, score S T d) = 75) := by
  have := h.first.lower
  have := h.second.lower
  have := h.first.upper
  have := h.second.upper
  have := h.complete
  have hS : S.card = 4 ∨ S.card = 5 := by omega
  have hT : T.card = 4 ∨ T.card = 5 := by omega
  rw [size, score_total]
  rcases hS with a|a <;> rcases hT with b|b <;> rw [a, b] <;> first | decide | omega

private theorem larger (h : ProductSize U V p q) (hl : p+q ≤ 3) (hh : 3 ≤ p+q) :
    (size U V = 14 ∧ ((∑ d, score U V d) = 151 ∨ (∑ d, score U V d) = 156)) ∨
    (size U V = 15 ∧ (∑ d, score U V d) = 175) := by
  have := h.first.pos
  have := h.second.pos
  have := h.first.lower
  have := h.second.lower
  have := h.first.upper
  have := h.second.upper
  have := h.complete
  have hU : U.card = 4 ∨ U.card = 5 ∨ U.card = 9 ∨ U.card = 10 := by omega
  have hV : V.card = 4 ∨ V.card = 5 ∨ V.card = 9 ∨ V.card = 10 := by omega
  rw [size, score_total]
  rcases hU with a|a|a|a <;> rcases hV with b|b|b|b <;> rw [a, b] <;> first | decide | omega

/-- The possible mass pairs for the supports and the scaled profile. -/
@[expose] def inventory (m v : ℤ) : Prop :=
  (m = 18 ∧ v = 7) ∨ (m = 19 ∧ v = 4) ∨ (m = 20 ∧ v = 1) ∨
  (m = 23 ∧ (v = -3 ∨ v = -4)) ∨ (m = 24 ∧ (v = -5 ∨ v = -6 ∨ v = -7)) ∨
  (m = 25 ∧ v = -8)

theorem mass (h : ProductSize S T 1 1) (g : ProductSize U V p q)
    (hu : p+q ≤ 3) {v : Weights}
    (ht : ∀ d, 5 * v d + (size S T + size U V - 15) = score S T d + score U V d) :
    inventory (size S T + size U V) (∑ i, v i) := by
  have he := sum_congr (s₁ := univ) rfl (fun d _ => ht d)
  have hn : (univ : Mask).card = 29 := by decide
  rw [sum_add_distrib, ← mul_sum, sum_const, hn, nsmul_eq_mul, Nat.cast_ofNat,
    sum_add_distrib] at he
  have := pair h
  unfold inventory
  by_cases hh : 3 ≤ p+q
  · have := larger g hu hh
    omega
  have := g.first.pos
  have := g.second.pos
  obtain rfl : p = 1 := by omega
  obtain rfl : q = 1 := by omega
  have := pair g
  omega

end ConductorDescent.NineMotion.Middle
