module

public import Cyc22LiteralResidualEulerNumeralReduction
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

/-- Ordered pair of site masks in the order-22 incidence calculation. -/
abbrev Masks := C22OrderedSiteMasks

/-- Physical rows U and original unselected coordinate columns V. -/
def shape (m n : ℕ) : Finset Masks :=
  ((Finset.univ : Finset (Fin 22)).powersetCard m) ×ˢ
    ((Finset.univ : Finset (Fin 22)).powersetCard n)

theorem mem_shape {p : Masks} {m n : ℕ} :
    p ∈ shape m n ↔ p.1.card = m ∧ p.2.card = n := by
  simp only [shape, Finset.mem_product, Finset.mem_powersetCard, Finset.subset_univ, true_and]

/-- Extending the selected labels adds rows but *removes* columns. -/
def faces (s : ℕ) (p : Masks) : Finset Masks :=
  (((Finset.univ : Finset (Fin 22)).powersetCard s).filter (p.1 ⊆ ·)) ×ˢ
    (p.2.powersetCard s)

/-- Removing selected labels deletes rows and restores columns. -/
@[expose] def children (m n : ℕ) (T : Masks) : Finset Masks :=
  (T.1.powersetCard m) ×ˢ
    (((Finset.univ : Finset (Fin 22)).powersetCard n).filter (T.2 ⊆ ·))

theorem mem_faces {p T : Masks} {s : ℕ} :
    T ∈ faces s p ↔ T ∈ shape s s ∧ p.1 ⊆ T.1 ∧ T.2 ⊆ p.2 := by
  simp only [faces, Finset.mem_product, Finset.mem_filter, Finset.mem_powersetCard,
    Finset.subset_univ, true_and, mem_shape]
  constructor
  · rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩
    exact ⟨⟨h₁,h₄⟩,h₂,h₃⟩
  · rintro ⟨⟨h₁,h₄⟩,h₂,h₃⟩
    exact ⟨⟨h₁,h₂⟩,h₃,h₄⟩

theorem mem_children {p T : Masks} {m n : ℕ} :
    p ∈ children m n T ↔ p ∈ shape m n ∧ p.1 ⊆ T.1 ∧ T.2 ⊆ p.2 := by
  simp only [children, Finset.mem_product, Finset.mem_filter, Finset.mem_powersetCard,
    Finset.subset_univ, true_and, mem_shape]
  constructor
  · rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩
    exact ⟨⟨h₂,h₃⟩,h₁,h₄⟩
  · rintro ⟨⟨h₂,h₃⟩,h₁,h₄⟩
    exact ⟨⟨h₁,h₂⟩,h₃,h₄⟩

/-- Number of choices of added rows and removed columns at the intermediate size. -/
@[expose] def multiplicity (m n s : ℕ) : ℕ :=
  Nat.choose (22-m) (s-m) * Nat.choose n (n-s)

theorem card_faces {p : Masks} {m n s : ℕ}
    (hp : p ∈ shape m n) (hm : m ≤ s) (hn : s ≤ n) :
    (faces s p).card = multiplicity m n s := by
  obtain ⟨h₁,h₂⟩ := mem_shape.mp hp
  have h : p.1.card ≤ s := by rw [h₁]; exact hm
  rw [faces, Finset.card_product,
    Finset.card_filter_powersetCard_subset _ _ _ (Finset.subset_univ _) h,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, h₁, h₂,
    ← Nat.choose_symm hn, multiplicity]

theorem multiplicity_pos {m n s : ℕ}
    (hm : m ≤ s) (hn : s ≤ n) (hs : s ≤ 22) :
    0 < multiplicity m n s := by
  unfold multiplicity
  exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))

/-- Double count on literal indexed sites, before restricting the score.
The square tie has multiplicity one, not two. -/
theorem count {m n s : ℕ} (hm : m ≤ s) (hn : s ≤ n) (g : Masks → ℤ) :
    (∑ T ∈ shape s s, ∑ p ∈ children m n T, g p) =
      (multiplicity m n s : ℤ) * ∑ p ∈ shape m n, g p := by
  calc
    _ = ∑ p ∈ shape m n, ∑ _T ∈ faces s p, g p := by
      refine Finset.sum_comm' (s := shape s s) (t := children m n)
        (t' := shape m n) (s' := faces s) (f := fun _T p => g p) ?_
      intro T p
      rw [mem_children, mem_faces]
      constructor
      · rintro ⟨hT,hp,h₁,h₂⟩
        exact ⟨⟨hT,h₁,h₂⟩,hp⟩
      · rintro ⟨⟨hT,h₁,h₂⟩,hp⟩
        exact ⟨hT,hp,h₁,h₂⟩
    _ = _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.sum_const, nsmul_eq_mul, card_faces hp hm hn]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
