module

public import ConductorDescent.Interval.TimePowers
public import ConductorDescent.Interval.TimeLengths
public import ConductorDescent.Interval.RowBlocks

/-!
# An overlap test for two large blocks

After taking a common power the two blocks give at most three
product labels. With at most one of the twenty-seven sites outside,
these labels cover at least twenty-five products at each lag.
Even eight cycles cannot do so unless one of their lengths divides
the chosen exponent.
-/

public section

namespace ConductorDescent.Interval.Time

universe u v

open Boundary Finset
open scoped Classical

variable {k q r m : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
    {S T : Finset G} {L : List ℕ}

omit [Group G] in
private theorem two_values (dis : Disjoint S T) (left : Block A q S) (right : Block A r T)
    (dv : q ∣ m) (dv' : r ∣ m) (pos : 0 < S.card) (pos' : 0 < T.card) :
    ∃ a b : ℂ, S.card + T.card ≤ ∑ x, if A x ^ m = a ∨ A x ^ m = b then 1 else 0 := by
  obtain ⟨s, hs⟩ := card_pos.mp pos
  obtain ⟨t, ht⟩ := card_pos.mp pos'
  refine ⟨A s ^ m, A t ^ m, ?_⟩
  rw [← card_union_of_disjoint dis, ← card_filter]
  apply card_le_card
  intro x hx
  refine mem_filter.mpr ⟨mem_univ x, ?_⟩
  rcases mem_union.mp hx with l | r
  · left
    obtain ⟨i, rfl⟩ := dv
    rw [pow_mul, pow_mul, left.2 x l s hs]
  · right
    obtain ⟨i, rfl⟩ := dv'
    rw [pow_mul, pow_mul, right.2 x r t ht]

private theorem three_values (hk : k ≠ 0) (row : IsRow k A) (t : G) (a b : ℂ) :
    2 * (∑ x, if A x ^ m = a ∨ A x ^ m = b then 1 else 0) ≤
      Fintype.card G + powerCount m 1 (products t A) +
        powerCount m (a / b) (products t A) + powerCount m (b / a) (products t A) := by
  let site := fun x => if A x ^ m = a ∨ A x ^ m = b then 1 else 0
  let edge := fun (c : ℂ) x => if (A x * star (A (x * t))) ^ m = c then 1 else 0
  have bound (x) : site x + site (x * t) ≤ 1 + edge 1 x + edge (a / b) x + edge (b / a) x := by
    dsimp only [site, edge]
    rw [star_eq_inv hk (row _), ← div_eq_mul_inv, div_pow]
    by_cases e : A x ^ m = A (x * t) ^ m
    · have d : A x ^ m / A (x * t) ^ m = 1 :=
        (div_eq_one_iff_eq (pow_ne_zero m (letter_ne_zero hk (row (x * t))))).mpr e
      rw [ite_eq_left d]
      split <;> split <;> omega
    by_cases s : A x ^ m = a ∨ A x ^ m = b
    · by_cases u : A (x * t) ^ m = a ∨ A (x * t) ^ m = b
      · rw [ite_eq_left s, ite_eq_left u]
        rcases s with h | h <;> rcases u with l | l
        · exact False.elim (e (h.trans l.symm))
        · rw [h, l, ite_eq_left rfl]
          omega
        · rw [h, l, ite_eq_left rfl]
          omega
        · exact False.elim (e (h.trans l.symm))
      rw [ite_eq_right u]
      split <;> omega
    rw [ite_eq_right s]
    split <;> omega
  have total := sum_le_sum (s := univ) (fun x _ => bound x)
  have again : (∑ x, site (x * t)) = ∑ x, site x := Equiv.sum_comp (Equiv.mulRight t) site
  simp only [sum_add_distrib, again, ← two_mul, sum_const, card_univ, smul_eq_mul, mul_one] at total
  rw [products, powerCount_row, powerCount_row, powerCount_row]
  exact total

theorem Packing.force_two {t : G} (h : Packing k (rowBag (correctedList A B t)) L)
    (ko : Odd k) (least : 7 = k.minFac) (n : Fintype.card G = 27) (size : L.sum = 56)
    (row : IsRow k A) (dis : Disjoint S T) (left : Block A q S) (right : Block A r T)
    (dv : q ∣ m) (dv' : r ∣ m) (pos : 0 < S.card) (pos' : 0 < T.card)
    (many : 26 ≤ S.card + T.card) : ∃ l ∈ L, l ∣ m := by
  by_contra! free
  obtain ⟨a, b, bound⟩ := two_values dis left right dv dv' pos pos'
  have lo := three_values (m := m) ko.pos.ne' row t a b
  have := h.products_le ko.pos.ne' free 1
  have := h.products_le ko.pos.ne' free (a / b)
  have := h.products_le ko.pos.ne' free (b / a)
  have := h.eight ko least size
  omega

end ConductorDescent.Interval.Time
