module

public import ConductorDescent.Boundary.Splitting
public import ConductorDescent.Statements.Cycles

/-!
# Products of the list entries

Each row of lag products telescopes, so the product of the corrected
list is one. On each odd cycle the product is the phase raised to the
cycle length.
-/

public section

namespace ConductorDescent.Interval

open Boundary

theorem phase_product (q : ℕ) (hq : q ≠ 0) (a : ℂ)
    (sum : q ∣ ∑ i : Fin q, i.val) : (cycleBag q a).prod = a ^ q := by
  change (∏ i : Fin q, a * root q ^ i.val) = a ^ q
  obtain ⟨s, hs⟩ := sum
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_pow_eq_pow_sum, hs, pow_mul, (root_primitive q hq).pow_eq_one, one_pow, mul_one]

universe u

variable {G : Type u} [Group G] [Fintype G]

private theorem row_product {k : ℕ} (hk : k ≠ 0) {A : G → ℂ}
    (h : IsRow k A) (t : G) :
    ∏ x, A x * star (A (x * t)) = 1 := by
  have inv (x) : A x * star (A (x * t)) = A x / A (x * t) := by
    rw [star_eq_inv hk (h _), div_eq_mul_inv]
  have shift : ∏ x, A (x * t) = ∏ x, A x := Equiv.prod_comp (Equiv.mulRight t) A
  simp only [inv, Finset.prod_div_distrib, shift]
  exact div_self (Finset.prod_ne_zero_iff.mpr fun x _ => letter_ne_zero hk (h x))

theorem corrected_product {k : ℕ} (hk : k ≠ 0) {A B : G → ℂ}
    (ha : IsRow k A) (hb : IsRow k B) (t : G) :
    (rowBag (correctedList A B t)).prod = 1 := by
  change (∏ x, correctedList A B t x) = 1
  rw [Fintype.prod_sum_type, Fintype.prod_option, Fintype.prod_option]
  simp only [correctedList, completedRow, Sum.elim_inl, Sum.elim_inr, Option.elim_none,
    Option.elim_some, one_mul]
  exact (congrArg₂ (· * ·) (row_product hk ha t) (row_product hk hb t)).trans (one_mul _)

end ConductorDescent.Interval
