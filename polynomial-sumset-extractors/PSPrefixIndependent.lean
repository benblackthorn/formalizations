module

public import PolynomialSums
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness

/-! Selecting independent shifts in a binary vector space. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

/-- A set of more than `2 ^ (h - 1)` binary vectors contains `h` independent vectors. -/
theorem exists_independent_of_card_gt_pow {n h : ℕ} (A : Finset (V n))
    (hA : 2 ^ (h - 1) < A.card) :
    ∃ z : Fin h → V n, (∀ j, z j ∈ A) ∧ LinearIndependent F z := by
  let W := Submodule.span F (A : Set (V n))
  have hsize : A.card ≤ 2 ^ Module.finrank F W := by
    calc
      A.card = Nat.card (A : Set (V n)) := by simp
      _ ≤ Nat.card W := Nat.card_mono (Set.toFinite _) Submodule.subset_span
      _ = 2 ^ Module.finrank F W := by
        rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card, ZMod.card]
  have hrank : h ≤ Module.finrank F W := by
    by_contra! hlt
    exact hA.not_ge (hsize.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  obtain ⟨b, hb, _, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq F (A : Set (V n))
  exact ⟨b ∘ Fin.castLE hrank, fun j => hb _, hli.comp _ (Fin.castLE_injective hrank)⟩

end PolynomialSums
