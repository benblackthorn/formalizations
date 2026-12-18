module

public import ConductorDescent.Interval.Upper.Population
public import ConductorDescent.SmallNorm.Agreements

/-!
# A cap on the total number of agreements at order thirty-four
-/

public section

namespace ConductorDescent.Interval.Upper

open Boundary Further.Range

universe u

variable {k p r q h j : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
  {X Y : Multiset ℂ}

open Finset
open scoped Classical

variable {z : ℂ}
  {w : Triple k A} {v : Triple k B}

open SmallNorm

namespace Triple

theorem bound_34 (hk : 0 < k) (two : w.TwoPrimes) (n : Fintype.card G = 34) :
    ∃ d : ℂ, ∀ z, powerCount 13 z (rowBag A) ≤
      if w.e = 0 then 4 else 2 + 13 * (if z = d then 1 else 0) := by
  obtain ⟨a, c⟩ := at_34 two n
  have cnt := w.codes_size 13
  have h (z : ℂ) := population_bound hk (by decide : Nat.Prime 13)
    (fun i => (two i).symm) (by decide : (13 : ℕ) ≠ 11) z
  rcases w.mark with e | e
  · refine ⟨1, fun z => ?_⟩
    have low := Multiset.count_le_card z (w.codes 13)
    have hi := h z
    have step := w.adjust 13 z
    rw [e] at step
    rw [ite_eq_left e]
    split_ifs at step <;> omega
  obtain ⟨d, eq⟩ := Multiset.card_eq_one.mp (cnt.trans (c.trans e))
  refine ⟨d, fun z => ?_⟩
  have hi := h z
  rw [eq, Multiset.count_singleton] at hi
  have step := w.adjust 13 z
  rw [e] at step
  rw [ite_eq_right (by omega : w.e ≠ 0)]
  split_ifs at step hi ⊢ <;> omega

theorem agreements_34 (hk : 0 < k) (two : w.TwoPrimes) (n : Fintype.card G = 34) :
    agreements 13 (rowBag A) ≤ 263 := by
  obtain ⟨d, cap⟩ := bound_34 hk two n
  rw [agreements, rowBag, Multiset.map_map]
  change ∑ x, powerCount 13 (A x ^ 13) (rowBag A) ≤ 263
  refine le_trans (sum_le_sum fun x _ => cap (A x ^ 13)) ?_
  by_cases e : w.e = 0
  · simp [e, n]
  have lim := cap d
  rw [ite_eq_right e, ite_eq_left rfl] at lim
  simp only [ite_eq_right e, sum_add_distrib, sum_const, card_univ, n, smul_eq_mul, ← mul_sum,
    ← powerCount_row]
  omega

end Triple

variable [Group G]

theorem agreement_budget (b : Bounds k 11 G) (pair : (A, B) ∈ legendrePairs k G)
    (n : Fintype.card G = 34) (first : w.TwoPrimes) (last : v.TwoPrimes) :
    ∑ t ∈ univ.erase 1, powerCount 13 1 (rowBag (correctedList A B t)) ≤ 524 := by
  let f (t : G) := powerCount 13 1 (rowBag (correctedList A B t))
  have a := Triple.agreements_34 b.odd.pos first n
  have c := Triple.agreements_34 b.odd.pos last n
  have ha : IsRow k A := pair.1
  have hb : IsRow k B := pair.2.1
  have total : ∑ t, f t = 2 * Fintype.card G + agreements 13 (rowBag A) +
      agreements 13 (rowBag B) := by
    simp only [f, corrected_count, sum_add_distrib, agreement_total b.odd.pos ha,
      agreement_total b.odd.pos hb, sum_const, card_univ, smul_eq_mul,
      Nat.mul_comm (Fintype.card G) 2]
  have one (A : G → ℂ) (ha : IsRow k A) : powerCount 13 1 (products 1 A) = 34 := by
    have eq (x) : A x * star (A x) = 1 := by
      rw [star_eq_inv b.hk.ne_zero (ha x), mul_inv_cancel₀ (letter_ne_zero b.hk.ne_zero (ha x))]
    simp only [products, powerCount_row, mul_one, eq, one_pow, ite_true,
      sum_const, card_univ, n, smul_eq_mul]
  have base : f 1 = 70 := by
    unfold f
    rw [corrected_count, one A ha, one B hb]
  rw [← sum_erase_add _ f (mem_univ 1)] at total
  change ∑ t ∈ univ.erase 1, f t ≤ 524
  omega

end ConductorDescent.Interval.Upper
