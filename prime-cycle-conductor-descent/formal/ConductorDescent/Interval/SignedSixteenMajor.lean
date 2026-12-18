module

public import ConductorDescent.Interval.SignedSixteenCounts

/-!
# Low-agreement shifts of a row with a large class

Bound a prescribed difference by counting its two possible crossings
of the large class. Three translates of the large class also force
enough pairwise agreements to rule out a product of two low-agreement
shifts among those shifts.
-/

public section

namespace ConductorDescent.Interval.SignedEven

open Digits Finset
open scoped Classical

universe u

variable {G : Type u} [Fintype G] [Group G] {a : G → Fin 5} {j : Fin 5}

private theorem following (t : G) (f : G → ℕ) : ∑ x, f (x*t) = ∑ x, f x :=
  Equiv.sum_comp (Equiv.mulRight t) f

theorem Major.difference (h : Major a j) (n : Fintype.card G = 16) (t : G)
    {d : Fin 5} (ne : d ≠ 0) : column a t d ≤ column a t 0 + 4 := by
  have point : ∀ i k j d : Fin 5, d ≠ 0 →
      (if i-k = d then 1 else 0) + (if i = j then 1 else 0) + (if k = j then 1 else 0) ≤
        1 + (if i-k = 0 then 1 else 0) + (if i = j+d then 1 else 0) +
          (if k = j-d then 1 else 0) := by decide +kernel
  have s := sum_le_sum (s := univ) fun x _ => point (a x) (a (x*t)) j d ne
  have change (i : Fin 5) :
      (∑ x, if a (x*t) = i then 1 else 0) = (sites a i).card := by
    rw [following t (fun x => if a x = i then 1 else 0),sites,card_filter]
  have atSite (i : Fin 5) : (∑ x, if a x = i then 1 else 0) = (sites a i).card := by
    rw [sites,card_filter]
  simp only [sum_add_distrib,change,atSite,sum_const,card_univ,smul_eq_mul,mul_one] at s
  have v := h.2 (j+d) (by simpa using ne)
  have w := h.2 (j-d) (by simpa using ne)
  have u := h.1
  unfold column
  omega

theorem Major.triangle (h : Major a j) (n : Fintype.card G = 16) (t v : G) :
    8 ≤ column a t 0 + column a v 0 + column a (t*v) 0 := by
  have point : ∀ i k l j : Fin 5,
      (if i = j then 1 else 0) + (if k = j then 1 else 0) + (if l = j then 1 else 0) ≤
        1 + (if i-k = 0 then 1 else 0) + (if k-l = 0 then 1 else 0) +
          (if i-l = 0 then 1 else 0) := by decide +kernel
  have s := sum_le_sum (s := univ) fun x _ => point (a x) (a (x*t)) (a (x*t*v)) j
  have change (b : G) :
      (∑ x, if a (x*b) = j then 1 else 0) = (sites a j).card := by
    rw [following b (fun x => if a x = j then 1 else 0),sites,card_filter]
  have atSite : (∑ x, if a x = j then 1 else 0) = (sites a j).card := by
    rw [sites,card_filter]
  simp only [sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one] at s
  rw [following t (fun x => if a x - a (x*v) = 0 then 1 else 0)] at s
  simp only [mul_assoc,change,atSite] at s
  have := h.1
  unfold column
  omega

theorem Major.few (h : Major a j) (n : Fintype.card G = 16) (T : Finset G)
    (low : ∀ t ∈ T, column a t 0 ≤ 2) : T.card ≤ 8 := by
  by_contra! bad
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < T.card by omega)
  let U := T.image (t*·)
  have eq : U.card = T.card := card_image_of_injective _ (mul_right_injective t)
  have size : (T ∪ U).card ≤ 16 := (card_le_univ _).trans_eq n
  have := card_inter_add_card_union T U
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (T ∩ U).card by omega)
  obtain ⟨hit,mem⟩ := mem_inter.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp mem
  have := h.triangle n t v
  have := low t ht
  have := low v hv
  have := low _ hit
  omega

end ConductorDescent.Interval.SignedEven
