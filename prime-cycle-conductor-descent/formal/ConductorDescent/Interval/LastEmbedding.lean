module

public import ConductorDescent.Interval.TimeBlocks
import ConductorDescent.Interval.Realization

/-!
# Placing three cycles on distinct occurrences

Use the inclusion of bags to choose the occurrences, even
when the two seven-cycles have identical phases.
-/

public section

namespace ConductorDescent.Interval.Last

universe u v

open Boundary Finset Time
open scoped Classical

variable {k q : ℕ} {G : Type u} [Fintype G] {A : G → ℂ} {a b c : ℂ}

private theorem combined_three (a b c : ℂ) (q : ℕ) :
    rowBag (Sum.elim (fun i : Fin 7 => a * root 7 ^ i.val)
      (Sum.elim (fun j : Fin 7 => b * root 7 ^ j.val)
        (fun l : Fin q => c * root q ^ l.val))) =
      cycleBag 7 a + (cycleBag 7 b + cycleBag q c) := by
  ext z
  rw [Multiset.count_add, Multiset.count_add, cycleBag, cycleBag, cycleBag,
    count_rowBag, count_rowBag, count_rowBag, count_rowBag]
  simp only [occurrences, card_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rfl

theorem embedding (hk : k ≠ 0) (qp : q.Prime)
    (ha : a ∈ roots k) (hb : b ∈ roots k) (hc : c ∈ roots k)
    (sub : cycleBag 7 a + (cycleBag 7 b + cycleBag q c) ≤ rowBag A) :
    ∃ S T R : Finset G, Disjoint S T ∧ Disjoint S R ∧ Disjoint T R ∧
      S.card = 7 ∧ T.card = 7 ∧ R.card = q ∧
      Block A 7 S ∧ Block A 7 T ∧ Block A q R := by
  rw [← combined_three] at sub
  obtain ⟨e, val⟩ := embed_bags sub
  let f := fun i : Fin 7 => e (.inl i)
  let g := fun i : Fin 7 => e (.inr (.inl i))
  let h := fun i : Fin q => e (.inr (.inr i))
  refine ⟨univ.image f, univ.image g, univ.image h, ?_, ?_, ?_, ?_, ?_, ?_,
    image_block (by decide) (letter_ne_zero hk ha) f (fun i => val (.inl i)),
    image_block (by decide) (letter_ne_zero hk hb) g (fun i => val (.inr (.inl i))),
    image_block qp (letter_ne_zero hk hc) h (fun i => val (.inr (.inr i)))⟩
  · apply disjoint_left.mpr
    intro x l r
    obtain ⟨i, _, rfl⟩ := mem_image.mp l
    obtain ⟨j, _, eq⟩ := mem_image.mp r
    exact Sum.inr_ne_inl (e.injective eq)
  · apply disjoint_left.mpr
    intro x l r
    obtain ⟨i, _, rfl⟩ := mem_image.mp l
    obtain ⟨j, _, eq⟩ := mem_image.mp r
    exact Sum.inr_ne_inl (e.injective eq)
  · apply disjoint_left.mpr
    intro x l r
    obtain ⟨i, _, rfl⟩ := mem_image.mp l
    obtain ⟨j, _, eq⟩ := mem_image.mp r
    exact Sum.inr_ne_inl (Sum.inr.inj (e.injective eq))
  · rw [card_image_of_injective _ (show Function.Injective f from
        e.injective.comp Sum.inl_injective), card_univ, Fintype.card_fin]
  · rw [card_image_of_injective _ (show Function.Injective g from
        e.injective.comp (Sum.inr_injective.comp Sum.inl_injective)),
      card_univ, Fintype.card_fin]
  rw [card_image_of_injective _ (show Function.Injective h from
      e.injective.comp (Sum.inr_injective.comp Sum.inr_injective)), card_univ, Fintype.card_fin]

end ConductorDescent.Interval.Last
