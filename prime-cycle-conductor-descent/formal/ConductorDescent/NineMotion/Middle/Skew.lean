module

public import ConductorDescent.NineMotion.Middle.Form
public import ConductorDescent.NineMotion.TwoProducts
import Mathlib.Algebra.Field.ZMod

/-!
# The exceptional lag

Each directed crossing uses at most five sites. If the difference
of the two pooled counts is ten then the first five-set is a
translate of the second. The sums of the sites determine the lag.
-/

public section

namespace ConductorDescent.NineMotion.Middle

open Finset ThinProducts

variable {S T U V : Mask} {p q : ℕ} {d t : Site}

private theorem bound (S T : Mask) (d : Site) :
    differenceCount S T d ≤ S.card ∧ differenceCount S T d ≤ T.card := by
  constructor
  · rw [column_count]
    exact card_filter_le _ _
  apply le_trans (b := (T.filter fun i => i + d ∈ S).card) _ (card_filter_le _ _)
  rw [column_count]
  refine card_le_card_of_injOn (fun i => i-d) ?_ ?_
  · intro x hx
    obtain ⟨h, he⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨he, by simpa using h⟩
  exact fun _ _ _ _ he => sub_left_inj.mp he

private theorem even_self (S : Mask) (d : Site) :
    differenceCount S S (-d) = differenceCount S S d := by
  simp only [column_count, sub_neg_eq_add]
  apply card_bij' (fun i _ => i+d) (fun i _ => i-d)
  · intro i hi
    simp only [mem_filter, add_sub_cancel_right] at hi ⊢
    exact hi.symm
  · intro i hi
    simp only [mem_filter, sub_add_cancel] at hi ⊢
    exact hi.symm
  · exact fun _ _ => add_sub_cancel_right _ _
  exact fun _ _ => sub_add_cancel _ _

private theorem skew_row (h : ProductSize S T p q) (hu : p+q ≤ 3) (d : Site) :
    score S T d - score S T (-d) ≤ 5 ∧
      (5 ≤ score S T d - score S T (-d) → 5 ≤ differenceCount S T d) := by
  have := h.first.pos
  have := h.second.pos
  have := h.first.upper
  have := h.second.upper
  have := bound S T d
  rw [score, score, even_self, even_self]
  omega

theorem skew_two (h : ProductSize S T 1 1) (g : ProductSize U V p q)
    (hu : p+q ≤ 3) (d : Site) :
    score S T d + score U V d - (score S T (-d) + score U V (-d)) ≤ 10 ∧
      (10 ≤ score S T d + score U V d - (score S T (-d) + score U V (-d)) →
        5 ≤ differenceCount S T d) := by
  have := skew_row h (by decide) d
  have := skew_row g hu d
  omega

private theorem sum_shift (h : ProductSize S T 1 1) (hd : 5 ≤ differenceCount S T d) :
    ∑ i ∈ T, i = (∑ i ∈ S, i) - 5 * d := by
  have hS : S.card = 5 := by
    have := h.first.upper
    have := (bound S T d).1
    omega
  have hT : T.card = 5 := by
    have := h.second.upper
    have := (bound S T d).2
    omega
  have hc : differenceCount S T d = S.card := le_antisymm (bound S T d).1 (by omega)
  rw [column_count, card_filter_eq_iff] at hc
  have hi : Set.InjOn (fun i => i-d) (S : Set Site) := by
    intro i _ j _ he
    exact sub_left_inj.mp he
  have he : S.image (fun i => i-d) = T := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr hc) ?_
    rw [card_image_of_injOn hi, hT, hS]
  rw [← he, sum_image hi, sum_sub_distrib, sum_const, hS, nsmul_eq_mul]
  rw [Nat.cast_ofNat]

theorem one_shift (h : ProductSize S T 1 1) (hd : 5 ≤ differenceCount S T d)
    (ht : 5 ≤ differenceCount S T t) : d = t := by
  have he := (sum_shift h hd).symm.trans (sum_shift h ht)
  let : Fact (Nat.Prime 29) := ⟨by decide⟩
  exact mul_left_cancel₀ (by decide : (5 : Site) ≠ 0) (sub_right_inj.mp he)

end ConductorDescent.NineMotion.Middle
