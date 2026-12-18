module

public import ConductorDescent.Interval.Small.SignedProducts
public import ConductorDescent.Interval.LabelsWithin

/-!
# Signed counts in the three slots of a completed row
-/

public section

namespace ConductorDescent.Interval.Small.Signs

open Boundary Finset Labels
open scoped Classical

universe u

variable {k j : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ} {χ : G → ℤ} {z w : ℂ}

local notation "Idx" => Option (Fin 2)

variable (P : Marked k 5 (Fin 2) A) (Q : Marked k 5 (Fin 2) B)

/-- The added occurrence receives no weight. -/
@[expose]
noncomputable def charge (χ : G → ℤ) (i : Idx) : ℤ := ∑ x ∈ P.slots.sites i, χ x

private theorem by_slot (f : G → ℤ) :
    ∑ x, f x = ∑ i : Idx, ∑ x ∈ P.slots.sites i, f x := by
  simp only [Slots.sites, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single_of_mem (P.slots.slot x) (mem_univ _), ite_eq_left rfl]
  exact fun i _ hi => ite_eq_right hi.symm

theorem total [Group G] (h : Balanced χ) :
    charge P χ none + (charge P χ (some 0) + charge P χ (some 1)) = 0 := by
  have e := h.total
  rw [by_slot P, Fintype.sum_option, Fin.sum_univ_two] at e
  exact e

theorem parity [Group G] (h : Balanced χ) (i : Idx) :
    charge P χ i % 2 = if i = none then 0 else 1 := by
  have div : (2 : ℤ) ∣ ∑ x ∈ P.slots.sites i, (χ x - 1) := by
    apply dvd_sum
    intro x _
    rcases h.sign x with a | a <;> rw [a] <;> decide
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one] at div
  have size := P.slots.card_sites (by decide) i
  unfold charge
  split_ifs at * <;> omega

theorem mass (l : IsRow k A) (d : Label k) :
    products χ A 5 (value d) =
    ∑ i : Idx, ∑ j : Idx, if gap P.code i j = d then charge P χ i * charge P χ j else 0 := by
  have eq (x y : G) : (A x * star (A y)) ^ 5 = value d ↔
      gap P.code (P.slots.slot x) (P.slots.slot y) = d := by
    rw [← value_injective.eq_iff (a := gap P.code (P.slots.slot x) (P.slots.slot y)),
      gap, value_sub, P.at_site, P.at_site, star_eq_inv P.hk (l _), ← div_eq_mul_inv, div_pow]
  rw [products, by_slot P]
  apply sum_congr rfl
  intro i _
  conv_lhs => arg 2; ext x; rw [by_slot P]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [charge, charge, sum_mul]
  by_cases e : gap P.code i j = d
  · rw [ite_eq_left e]
    refine sum_congr rfl fun x hx => ?_
    rw [mul_sum]
    refine sum_congr rfl fun y hy => ?_
    simp only [eq, P.slots.mem_sites.mp hx, P.slots.mem_sites.mp hy, e, ite_true]
  rw [ite_eq_right e]
  apply sum_eq_zero
  intro x hx
  apply sum_eq_zero
  intro y hy
  simp only [eq, P.slots.mem_sites.mp hx, P.slots.mem_sites.mp hy, e, ite_false]

theorem diagonal [Group G] (h : Balanced χ) (n : Fintype.card G = 14)
    (l : IsRow k A) (da : Distinct P) : products χ A 1 1 = 14 := by
  have prod (x y : G) : (A x * star (A y)) ^ 1 = 1 ↔ x = y := by
    rw [pow_one, star_eq_inv P.hk (l y), ← div_eq_mul_inv,
      div_eq_one_iff_eq (letter_ne_zero P.hk (l _)), (Labels.injective P da).eq_iff]
  have sq (x : G) : χ x * χ x = 1 := by rcases h.sign x with u | u <;> simp [u]
  simp only [products, prod, sum_ite_eq, mem_univ, ite_true, sq]
  simp [n]

theorem squares (l : IsRow k A) (da : Distinct P) :
    products χ A 5 1 = charge P χ none ^ 2 + (charge P χ (some 0) ^ 2 +
      charge P χ (some 1) ^ 2) := by
  have eq (i j : Idx) : gap P.code i j = 0 ↔ i = j := sub_eq_zero.trans da.eq_iff
  rw [← value_zero (k := k), mass P l]
  simp only [eq, sum_ite_eq, mem_univ, ite_true, sq]
  rw [Fintype.sum_option, Fin.sum_univ_two]

end ConductorDescent.Interval.Small.Signs
