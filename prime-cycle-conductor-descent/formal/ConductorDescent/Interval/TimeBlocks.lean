module

public import ConductorDescent.Interval.RowBlocks
import ConductorDescent.Interval.Realization

/-!
# Selecting two full cycles from a row

An inclusion of bags embeds the smaller occurrence type, even when
the phases coincide. The two embedded blocks are disjoint.
-/

public section

namespace ConductorDescent.Interval.Time

universe u v

open Boundary Finset
open scoped Classical

variable {k q r : ℕ} {G : Type u} {I : Type v} [Fintype G] {A : G → ℂ}

theorem embed_bags [Fintype I] {B : I → ℂ} (sub : rowBag B ≤ rowBag A) :
    ∃ e : I ↪ G, ∀ i, A (e i) = B i := by
  have le (z : ℂ) : Fintype.card {i // B i = z} ≤ Fintype.card {x // A x = z} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simpa only [count_rowBag, occurrences] using Multiset.le_iff_count.mp sub z
  let e (z : ℂ) := (Function.Embedding.nonempty_of_card_le (le z)).some
  let f : I → G := fun i => (e (B i) ⟨i, rfl⟩).val
  have val (i : I) : A (f i) = B i := (e (B i) ⟨i, rfl⟩).property
  refine ⟨⟨f, ?_⟩, val⟩
  intro i j eq
  have same := (val i).symm.trans ((congrArg A eq).trans (val j))
  have unique (z : ℂ) (h : B i = z) (g : B j = z) : i = j := by
    have reindex (x : I) {z : ℂ} (v : B x = z) : (e z ⟨x, v⟩).val = f x := by subst z; rfl
    exact congrArg Subtype.val ((e z).injective (Subtype.ext
      ((reindex i h).trans (eq.trans (reindex j g).symm))))
  exact unique (B j) same rfl

omit [Fintype G] in
theorem image_block (qp : q.Prime) {a : ℂ} (nz : a ≠ 0) (f : Fin q → G)
    (val : ∀ i, A (f i) = a * root q ^ i.val) : Block A q (univ.image f) := by
  constructor
  · intro x hx y hy eq
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hy
    rw [val, val] at eq
    exact congrArg f (cycle_entry_injective qp nz eq)
  · intro x hx y hy
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hy
    rw [val, val, cycle_entry_power _ _ _ qp.pos, cycle_entry_power _ _ _ qp.pos]

theorem full_blocks (hk : k ≠ 0) (qp : q.Prime) (rp : r.Prime)
    {a b : ℂ} (ha : a ∈ roots k) (hb : b ∈ roots k)
    (sub : cycleBag q a + cycleBag r b ≤ rowBag A) :
    ∃ S T : Finset G, Disjoint S T ∧ S.card = q ∧ T.card = r ∧ Block A q S ∧ Block A r T := by
  rw [← combined] at sub
  obtain ⟨e, val⟩ := embed_bags sub
  let f : Fin q → G := fun i => e (.inl i)
  let g : Fin r → G := fun j => e (.inr j)
  refine ⟨univ.image f, univ.image g, ?_, ?_, ?_, image_block qp
    (letter_ne_zero hk ha) f (fun i => val (.inl i)),
    image_block rp (letter_ne_zero hk hb) g (fun j => val (.inr j))⟩
  · apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    obtain ⟨j, _, eq⟩ := mem_image.mp hy
    exact Sum.inr_ne_inl (e.injective eq)
  · rw [card_image_of_injective _ (show Function.Injective f from
        e.injective.comp Sum.inl_injective),
      card_univ, Fintype.card_fin]
  · rw [card_image_of_injective _ (show Function.Injective g from
        e.injective.comp Sum.inr_injective),
      card_univ, Fintype.card_fin]

end ConductorDescent.Interval.Time
