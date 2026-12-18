module

public import ConductorDescent.NineMotion.Unequal.Terms
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A bound for every family of large products

Each record has a centered set H of absent lags, a canonical
ten-site mask U and a mask V in the indicated complement.
The cardinality bound applies to any family of such records.
-/

public section

namespace ConductorDescent.NineMotion.Unequal

open Triples Finset
open Twin renaming Triple → Record

/-- Restrictions before imposing the mass bound. -/
structure Valid (x : Record) : Prop where
  size : x.1.card = 4 ∨ x.1.card = 5
  center : ∑ t ∈ x.1, t = 0
  normal : Twin.Normal x.2.1
  length : x.2.2.card = 14 - x.1.card
  vacant : x.2.2 ⊆ free x.1 x.2.1

private def group (i j : ℕ) : Finset Record :=
  let H := holesAt i
  let U := Twin.seed j
  ((free H U).powersetCard (14 - H.card)).image fun V => (H, U, V)

private def family (n m : ℕ) : Finset Record :=
  (range n).biUnion fun i => (range m).biUnion (group i)

private theorem enter {x : Record} (h : Valid x) {n m : ℕ} (hn : n = 4914) (hm : m = 24739) :
    x ∈ family n m := by
  obtain ⟨i, hi, he⟩ := centered_holes h.size h.center
  obtain ⟨j, hj, a, b, ha, hf⟩ := Twin.normalize h.normal.card
  have hs := h.normal.unique (Twin.normal_seed hj) ha hf
  refine mem_biUnion.mpr ⟨i, mem_range.mpr (hi.trans_le hn.ge), mem_biUnion.mpr
    ⟨j, mem_range.mpr (hj.trans_le hm.ge), ?_⟩⟩
  rw [group, he, ← hs]
  exact mem_image.mpr ⟨x.2.2, mem_powersetCard.mpr ⟨h.vacant, h.length⟩, rfl⟩

private theorem group_bound (i j : ℕ) : (group i j).card ≤
    (free (holesAt i) (Twin.seed j)).card.choose (14 - (holesAt i).card) := by
  rw [group]
  refine card_image_le.trans ?_
  rw [card_powersetCard]

private theorem bound (n m : ℕ) : (family n m).card ≤
    ∑ i ∈ range n, ∑ j ∈ range m,
      (free (holesAt i) (Twin.seed j)).card.choose (14 - (holesAt i).card) := by
  rw [family]
  refine card_biUnion_le.trans (sum_le_sum fun i _ => ?_)
  exact card_biUnion_le.trans (sum_le_sum fun j _ => group_bound i j)

theorem family_bound (F : Finset Record) (hf : ∀ x ∈ F, Valid x) : F.card ≤ 836543 := by
  have h (n m : ℕ) (hn : n = 4914) (hm : m = 24739) : F.card ≤ 836543 := by
    have hs : F ⊆ family n m := fun x hx => enter (hf x hx) hn hm
    refine (card_le_card hs).trans ((bound n m).trans ?_)
    rw [hn, hm, count_all]
  exact h 4914 24739 rfl rfl

theorem family_full {F : Finset Record} (hf : ∀ x ∈ F, Valid x)
    (hc : F.card = 836543) {x : Record} (h : Valid x) : x ∈ F := by
  by_contra he
  have hb := family_bound (insert x F) (by
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact h
    exact hf y hy)
  rw [card_insert_of_notMem he, hc] at hb
  omega

end ConductorDescent.NineMotion.Unequal
