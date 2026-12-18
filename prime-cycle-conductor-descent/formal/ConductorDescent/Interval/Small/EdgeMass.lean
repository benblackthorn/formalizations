module

public import ConductorDescent.Interval.Small.Charges
public import ConductorDescent.Interval.Small.TriangleTests

/-!
# The contribution of one magnitude to the signed products
-/

public section

namespace ConductorDescent.Interval.Small.Signs

open Boundary Finset Labels
open scoped Classical

universe u

variable {k j : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ} {χ : G → ℤ} {z w : ℂ}

local notation "Idx" => Option (Fin 2)

variable (P : Marked k 5 (Fin 2) A) (Q : Marked k 5 (Fin 2) B)

/-- Sum the products of endpoint charges on the selected edges,
taking the two edges at the mark first. -/
@[expose]
noncomputable def weighted (a b c : ℤ) (d e f : ZMod 2) : ℤ :=
  (if d = 1 then a * b else 0) + (if e = 1 then a * c else 0) +
    (if f = 1 then b * c else 0)

/-- Select each edge whose difference has magnitude x. -/
@[expose]
noncomputable def weight (χ : G → ℤ) (x : Label k) : ℤ :=
  weighted (charge P χ none) (charge P χ (some 0)) (charge P χ (some 1))
    (pick x (P.code 0)) (pick x (P.code 1)) (pick x (P.code 0 - P.code 1))

variable {x : Label k}

private theorem both (op : x ≠ -x) (v : Label k) (b : ℤ) :
    (if pick x v = 1 then b else 0) =
      (if v = x then b else 0) + (if -v = x then b else 0) := by
  by_cases h : v = x
  · simp [h, pick, op.symm]
  simp [pick, h, neg_eq_iff_eq_neg]

theorem compute (l : IsRow k A) (lo : 5 ≤ k.minFac) (nx : x ≠ 0) :
    products χ A 5 (value x) = weight P χ x := by
  rw [mass P l, weight, weighted]
  have op := not_opposite lo nx
  simp only [both op, Fintype.sum_option, Fin.sum_univ_two, gap, Option.elim_none,
    Option.elim_some, sub_self, sub_zero, zero_sub, nx.symm, ite_false, zero_add, add_zero]
  rw [neg_sub, mul_comm (charge P χ (some 0)) (charge P χ none),
    mul_comm (charge P χ (some 1)) (charge P χ none),
    mul_comm (charge P χ (some 1)) (charge P χ (some 0))]
  ac_rfl

omit [Fintype G] in
private theorem representative (hx : Active P.code (pick x)) :
    ∃ z : ℂ, z ^ 5 = value x := by
  obtain ⟨i, hi⟩ := hx
  have seen : P.code i = x ∨ P.code i = -x := by
    by_contra bad
    simp [pick, bad] at hi
  have eq : value (P.code i) = P.turn (some i) ^ 5 := P.at_slot (some i)
  rcases seen with a | b
  · exact ⟨_, eq.symm.trans (congrArg value a)⟩
  refine ⟨(P.turn (some i))⁻¹, ?_⟩
  rw [inv_pow, ← eq, b, ← zero_sub, value_sub, value_zero, one_div, inv_inv]

theorem weight_dvd [Group G] (lo : 5 ≤ k.minFac) (n : Fintype.card G = 14)
    (h : Balanced χ) (l : IsRow k A) (r : IsRow k B)
    (cyc : ∀ t : G, t ≠ 1 → SplitsIntoCycles j 5 (correctedList A B t)) (nx : x ≠ 0)
    (hx : Active P.code (pick x)) : 5 ∣ weight P χ x + weight Q χ x := by
  obtain ⟨c, eq⟩ := representative P hx
  have m := identity h n P.hk l r cyc c
  rw [eq, compute P l lo nx, compute Q r lo nx] at m
  omega

end ConductorDescent.Interval.Small.Signs
