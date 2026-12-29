module

public import RFT41OrdinaryLegs

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary

open Module CategoryTheory CategoryTheory.Limits HomologicalComplex Preadditive
open scoped Classical

universe u

variable {A : Type u} [TopologicalSpace A] (s t : Set A)

variable (n : ℕ)

theorem cells_agree (a : simplexQ.{u} n ⟶ TopCat.of s) (b : simplexQ.{u} n ⟶ TopCat.of t)
    (h : a ≫ topInc (Set.subset_union_left : s ⊆ s ∪ t) =
      b ≫ topInc Set.subset_union_right) :
    cell n a ≫ (legS s t).f n = cell n b ≫ (legT s t).f n := by
  obtain ⟨c, ha, hb⟩ := both_inc s t a b h
  rw [← ha, ← hb, ← cell_post, ← cell_post, Category.assoc, Category.assoc]
  exact congrArg (fun y => cell n c ≫ y) (HomologicalComplex.congr_hom (legs_agree s t) n)

/-- A simultaneous extension from both sets of generators. No continuity
of a choice on the space of singular maps is required for a linear lift. -/
theorem factor_cell (z : simplexQ.{u} n ⟶ TopCat.of (s ∪ t : Set A)) :
    ∃ v : coeffQ.{u} ⟶ (glued s t).X n,
      (∀ a : simplexQ.{u} n ⟶ TopCat.of s, a ≫ topInc Set.subset_union_left = z →
        cell n a ≫ (legS s t).f n = v) ∧
      (∀ b : simplexQ.{u} n ⟶ TopCat.of t, b ≫ topInc Set.subset_union_right = z →
        cell n b ≫ (legT s t).f n = v) := by
  by_cases ha : ∃ a : simplexQ.{u} n ⟶ TopCat.of s, a ≫ topInc Set.subset_union_left = z
  · obtain ⟨a, ha⟩ := ha
    refine ⟨cell n a ≫ (legS s t).f n, ?_, ?_⟩
    · intro a' ha'
      rw [cancel_inc _ a' a (ha'.trans ha.symm)]
    · intro b hb
      exact (cells_agree s t n a b (ha.trans hb.symm)).symm
  by_cases hb : ∃ b : simplexQ.{u} n ⟶ TopCat.of t, b ≫ topInc Set.subset_union_right = z
  · obtain ⟨b, hb⟩ := hb
    refine ⟨cell n b ≫ (legT s t).f n, ?_, ?_⟩
    · exact fun a h => (ha ⟨a, h⟩).elim
    · intro b' hb'
      rw [cancel_inc _ b' b (hb'.trans hb.symm)]
  exact ⟨0, fun a h => (ha ⟨a, h⟩).elim, fun b h => (hb ⟨b, h⟩).elim⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary
