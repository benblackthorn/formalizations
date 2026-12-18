module

public import ConductorDescent.Boundary.Shortage
public import ConductorDescent.Statements.Cycles

/-!
# Products of translated odd cycles and corrected lists

An odd cycle has product equal to the common power of its entries.
Each product in a right lag cancels a denominator as the sites run
over a finite group.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary Finset

universe u

variable {k q : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}

theorem odd_cycle_product (odd : Odd q) (a : ℂ) : (cycleBag q a).prod = a ^ q := by
  have sum : q ∣ ∑ i : Fin q, i.val := by
    apply (Nat.coprime_two_right.mpr odd).dvd_of_dvd_mul_right
    rw [Fin.sum_univ_eq_sum_range (fun i => i), sum_range_id_mul_two]
    exact Nat.dvd_mul_right _ _
  obtain ⟨s, hs⟩ := sum
  change (∏ i : Fin q, a * root q ^ i.val) = a ^ q
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_pow_eq_pow_sum, hs,
    pow_mul, (root_primitive q odd.pos.ne').pow_eq_one, one_pow, mul_one]

theorem row_product (hk : 0 < k) (row : IsRow k A) (t : G) :
    ∏ x, A x * star (A (x * t)) = 1 := by
  have inv (x) : A x * star (A (x * t)) = A x / A (x * t) := by
    rw [star_eq_inv hk.ne' (row _), div_eq_mul_inv]
  have shift : ∏ x, A (x * t) = ∏ x, A x := Equiv.prod_comp (Equiv.mulRight t) A
  simp only [inv, prod_div_distrib, shift]
  exact div_self (prod_ne_zero_iff.mpr fun x _ => letter_ne_zero hk.ne' (row x))

/-- Both corrections have product one and each row telescopes separately. -/
theorem lag_product (hk : 0 < k) (hA : IsRow k A) (hB : IsRow k B) (t : G) :
    (rowBag (correctedList A B t)).prod = 1 := by
  change (∏ x, correctedList A B t x) = 1
  rw [Fintype.prod_sum_type, Fintype.prod_option, Fintype.prod_option]
  simp only [correctedList, completedRow, Sum.elim_inl, Sum.elim_inr, Option.elim_none,
    Option.elim_some, one_mul]
  exact (congrArg₂ (· * ·) (row_product hk hA t) (row_product hk hB t)).trans (one_mul _)

end ConductorDescent.SmallNorm
