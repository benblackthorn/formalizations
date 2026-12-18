module

public import ConductorDescent.Interval.Upper.CommonLabel
import ConductorDescent.Interval.ShortRows
import ConductorDescent.SmallNorm.PowerPeriods

/-!
# Three translates would require at least thirty-six positions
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

variable [Group G]

omit [Group G] in
private theorem three_sets {P Q R : Finset G} (n : Fintype.card G = 34)
    (p : 14 ≤ P.card) (q : 14 ≤ Q.card) (r : 14 ≤ R.card)
    (a : (P ∩ Q).card ≤ 2) (b : (P ∩ R).card ≤ 2) (c : (Q ∩ R).card ≤ 2) : False := by
  have x := card_union_add_card_inter P Q
  have y := card_union_add_card_inter (P ∪ Q) R
  rw [union_inter_distrib_right] at y
  have := card_union_le (P ∩ R) (Q ∩ R)
  have := card_le_univ (P ∪ Q ∪ R)
  omega

private theorem product_in_set (n : Fintype.card G = 34) {T : Finset G}
    (size : 18 ≤ T.card) : ∃ t ∈ T, ∃ u ∈ T, t * u ∈ T := by
  obtain ⟨t, ht⟩ := card_pos.mp (show 0 < T.card by omega)
  let U := T.image (t * ·)
  have len : U.card = T.card := card_image_of_injective _ (fun _ _ e => mul_left_cancel e)
  have := card_union_add_card_inter T U
  have := card_le_univ (T ∪ U)
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (T ∩ U).card by omega)
  obtain ⟨h, hu⟩ := mem_inter.mp hx
  obtain ⟨u, mem, rfl⟩ := mem_image.mp hu
  exact ⟨t, ht, u, mem, h⟩

private theorem no_three (n : Fintype.card G = 34) (a : IsRow 143 A) {d : ℂ}
    (freq : 14 ≤ powerCount 13 d (rowBag A)) {T : Finset G} (size : 18 ≤ T.card)
    (low : ∀ t ∈ T, powerCount 13 1 (products t A) ≤ 2) : False := by
  let X (s : G) := univ.filter fun x => A (x * s) ^ 13 = d
  have many (s : G) : 14 ≤ (X s).card := by
    rw [powerCount_row] at freq
    unfold X
    rw [card_filter]
    exact freq.trans_eq (Equiv.sum_comp (Equiv.mulRight s)
      (fun x => if A x ^ 13 = d then (1 : ℕ) else 0)).symm
  have few (s t : G) (ht : t ∈ T) : (X s ∩ X (s * t)).card ≤ 2 := by
    have h := low t ht
    rw [power_matches (by decide) a] at h
    refine (card_le_card_of_injOn (· * s) ?_ (fun _ _ _ _ e => mul_right_cancel e)).trans h
    intro x hx
    obtain ⟨l, r⟩ := mem_inter.mp hx
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [mul_assoc, (mem_filter.mp l).2, (mem_filter.mp r).2]
  obtain ⟨t, ht, u, hu, both⟩ := product_in_set n size
  exact three_sets n (many 1) (many t) (many (t * u))
    (by simpa only [one_mul] using few 1 t ht)
    (by simpa only [one_mul] using few 1 (t * u) both) (few t u hu)

theorem no_thirty_four (b : Bounds k 11 G) (pair : (A, B) ∈ legendrePairs k G)
    (n : Fintype.card G = 34) (mixed : ¬ (w.q = w.r ∧ w.r = w.s)) (v : Triple k B) : False := by
  have size : Fintype.card G = 34 ∨ Fintype.card G = 36 ∨ Fintype.card G = 38 := .inl n
  have h : Counts k 2 A B := by
    have r := counts b pair size mixed v
    rwa [n] at r
  have l := w.two_primes b pair size
  have r := v.two_primes b (swap_pair pair) size
  have first := mixed_aligned b pair l r h mixed
  have last := partner b pair n l r h mixed
  have a := confined b.hk.ne_zero pair l r first last h
  have c := confined b.hk.ne_zero (swap_pair pair) r l last first h.swap
  obtain ⟨d, many⟩ := frequent b.odd.pos n l a mixed
  obtain ⟨T, at_least, low⟩ := eighteen_shifts b pair n l r a c h
  exact no_three n a many at_least low

end ConductorDescent.Interval.Upper
