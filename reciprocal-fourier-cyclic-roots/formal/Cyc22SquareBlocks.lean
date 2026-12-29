module

public import Cyc22SquareIncidence
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

/-- Inclusion of the actual selected tags, not coordinate-mask inclusion. -/
abbrev Below (B T : Masks) : Prop := B.1 ⊆ T.1 ∧ T.2 ⊆ B.2

theorem below_antisymm {A B : Masks} (h : Below A B) (k : Below B A) : A = B :=
  Prod.ext (Finset.Subset.antisymm h.1 k.1) (Finset.Subset.antisymm k.2 h.2)

private theorem row_count (U X : Finset (Fin 22)) (m : ℕ)
    (hu : U ⊆ X) (hm : m ≤ X.card) :
    ((X.powersetCard m).filter (U ⊆ ·)).card =
      Nat.choose (X.card-U.card) (X.card-m) := by
  by_cases h : U.card ≤ m
  · rw [Finset.card_filter_powersetCard_subset U X m hu h]
    apply Nat.choose_symm_of_eq_add
    omega
  · have hu' := Finset.card_le_card hu
    rw [Nat.choose_eq_zero_of_lt (show X.card-U.card < X.card-m by omega)]
    refine Finset.card_filter_eq_zero_iff.mpr ?_
    intro S hS hU
    have h₁ := (Finset.mem_powersetCard.mp hS).2
    have h₂ := Finset.card_le_card hU
    omega

private theorem interval_eq (m n : ℕ) (B T : Masks) :
    ((children m n T).filter (Below B)) =
      ((T.1.powersetCard m).filter (B.1 ⊆ ·)) ×ˢ
        ((B.2.powersetCard n).filter (T.2 ⊆ ·)) := by
  apply Finset.ext
  intro p
  simp only [Finset.mem_filter, mem_children, mem_shape, Below, Finset.mem_product,
    Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨⟨h₁,h₂⟩,h₃,h₄⟩,h₅,h₆⟩
    exact ⟨⟨⟨h₃,h₁⟩,h₅⟩,⟨h₆,h₂⟩,h₄⟩
  · rintro ⟨⟨⟨h₃,h₁⟩,h₅⟩,⟨h₆,h₂⟩,h₄⟩
    exact ⟨⟨⟨h₁,h₂⟩,h₃,h₄⟩,h₅,h₆⟩

/-- B is the set of tags that must remain. Its complement within T
is the deletable block, with separate counts on the two shores. -/
@[expose] def ways (m n s : ℕ) (B : Masks) : ℕ :=
  Nat.choose (s-B.1.card) (s-m) * Nat.choose (B.2.card-s) (n-s)

theorem interval_card {m n s : ℕ} {T B : Masks}
    (hm : m ≤ s) (hn : s ≤ n) (hT : T ∈ shape s s) (hB : Below B T) :
    ((children m n T).filter (Below B)).card = ways m n s B := by
  obtain ⟨h₁,h₂⟩ := mem_shape.mp hT
  have hx : m ≤ T.1.card := by rw [h₁]; exact hm
  have hy : T.2.card ≤ n := by rw [h₂]; exact hn
  rw [interval_eq, Finset.card_product, row_count B.1 T.1 m hB.1 hx,
    Finset.card_filter_powersetCard_subset _ _ _ hB.2 hy, h₁, h₂, ways]

/-- The incidence contribution of any finite family of support cores.
This counts contacts, not the union of potentially overlapping blocks. -/
theorem interval_count {m n s : ℕ} {T : Masks} (D : Finset Masks)
    (hm : m ≤ s) (hn : s ≤ n) (hT : T ∈ shape s s) (hD : ∀ B ∈ D, Below B T) :
    (∑ p ∈ children m n T, ∑ B ∈ D, if Below B p then (1 : ℤ) else 0) =
      ∑ B ∈ D, (ways m n s B : ℤ) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun B hB => ?_
  rw [Finset.sum_boole, interval_card hm hn hT (hD _ hB)]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
