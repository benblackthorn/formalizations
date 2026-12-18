module

public import ConductorDescent.Interval.ShapePairs
public import ConductorDescent.Interval.LoneMark

/-!
# Three duplicated magnitudes fill every place

The three sets of occurrences are pairwise disjoint, each has size
at least two, and the ambient set has size six.
-/

public section

namespace ConductorDescent.Interval.Shape

universe u v

open Boundary Finset Labels Motion ConductorDescent.Interval.Basis
open scoped Classical

variable {k : ℕ} {x y z : Label k} {a b : Fin 3 → Label k}

private theorem left {i : Fin 3} (nx : a i ≠ 0)
    (ne : ¬ LoneMark a b i) (lo : 7 ≤ k.minFac) :
    2 ≤ (places (pair a b) (a i)).card := by
  by_contra! few
  have single := card_le_one.mp (Nat.le_of_lt_succ few)
  have unique (j) (eq : Same (pair a b j) (a i)) : j = Sum.inl i :=
    single j (mem_places.mpr eq) _ (mem_places.mpr (Same.refl _))
  apply ne
  refine ⟨nx, fun j h => Sum.inl.inj (unique (.inl j) (.inl h)), ?_, ?_, ?_⟩
  · intro j h
    have e := Sum.inl.inj (unique (.inl j) (.inr h))
    subst j
    have hit : 2 • a i = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp h
    exact nx (small_multiple (by decide) (by omega) hit)
  · exact fun j h => Sum.inr_ne_inl (unique (.inr j) (.inl h))
  exact fun j h => Sum.inr_ne_inl (unique (.inr j) (.inr h))

theorem repeated (lo : 7 ≤ k.minFac) (l : ∀ i, ¬ LoneMark a b i)
    (r : ∀ i, ¬ LoneMark b a i) (i : Place) (nz : pair a b i ≠ 0) :
    2 ≤ (places (pair a b) (pair a b i)).card := by
  rcases i with j | j
  · exact left nz (l j) lo
  have sub : (places (pair b a) (b j)).image Sum.swap ⊆ places (pair a b) (b j) := by
    intro t ht
    obtain ⟨s, hs, rfl⟩ := mem_image.mp ht
    rw [mem_places] at hs ⊢
    cases s <;> exact hs
  have e := card_le_card sub
  rw [card_image_of_injective _ (show Function.Injective (Sum.swap : Place → Place)
    from (Equiv.sumComm _ _).injective)] at e
  exact (left nz (r j) lo).trans e

theorem six {f : Place → Label k} (xy : ¬ Same x y) (xz : ¬ Same x z) (yz : ¬ Same y z)
    (nx : x ≠ 0) (ny : y ≠ 0) (nz : z ≠ 0) (a : 2 ≤ (places f x).card)
    (b : 2 ≤ (places f y).card) (c : 2 ≤ (places f z).card) :
    Paired f ∧ Cover ![x, y, z] f := by
  let U := places f x ∪ places f y ∪ places f z
  have total : U.card = (places f x).card + (places f y).card + (places f z).card := by
    exact (card_union_of_disjoint (disjoint_union_left.mpr
      ⟨separate xz f, separate yz f⟩)).trans (congrArg (· + _) (card_union_of_disjoint
        (separate xy f)))
  have card : (univ : Finset Place).card = 6 := by decide
  have top := card_le_card (subset_univ U)
  have eq : U = univ := eq_of_subset_of_card_le (subset_univ _) (by omega)
  have mem (i : Place) : (Same (f i) x ∨ Same (f i) y) ∨ Same (f i) z := by
    have mem : i ∈ U := eq.symm ▸ mem_univ _
    simpa only [U, mem_union, mem_places] using mem
  refine ⟨fun i => ?_, fun i => Or.inr ?_⟩
  · rcases mem i with (h | h) | h
    · exact ⟨h.symm.nz nx, by rw [h.places_eq]; omega⟩
    · exact ⟨h.symm.nz ny, by rw [h.places_eq]; omega⟩
    exact ⟨h.symm.nz nz, by rw [h.places_eq]; omega⟩
  rcases mem i with (h | h) | h
  · exact ⟨0, h⟩
  · exact ⟨1, h⟩
  exact ⟨2, h⟩

end ConductorDescent.Interval.Shape
