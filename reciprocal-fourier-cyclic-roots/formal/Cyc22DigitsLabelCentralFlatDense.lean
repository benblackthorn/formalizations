module

public import Cyc22DigitsLabelCentralFlatWidth
public import Cyc22ActualBalancedIndecomposableNoColoop
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

theorem live_card {q : C22ProjectiveRoot} {p : Masks}
    (h : Live q p) : (sites p).card = 22 := by
  obtain ⟨h₁,h₂⟩ := mem_shape.mp (mem_squareMasks.mp h.1).1
  have hs := shore_size p.2
  rw [sites_card]
  omega

theorem live_rank {q : C22ProjectiveRoot} {p : Masks}
    (h : Live q p) :
    (c22PhysicalProjectiveDecone q).centralRank (sites p) = 21 := by
  have hl := h.2.1
  rw [loss,live_card h] at hl
  omega

/-- Every proper subfamily is independent, including subsets
obtained by deleting Fourier rows and coordinates together. -/
theorem live_independent {q : C22ProjectiveRoot} {p : Masks}
    (h : Live q p) {A : Labels} (ha : A ⊆ sites p) (hne : A ≠ sites p) :
    (c22PhysicalProjectiveDecone q).centralRank A = A.card := by
  have hn : ¬ 0 < loss q A := by
    intro hp
    have hs := core_le_positive ha hp
    rw [(bin_zero h.1).mp h.2.2] at hs
    exact hne (Finset.Subset.antisymm ha hs)
  have hl := loss_nonneg q A
  unfold loss at hl hn
  omega

theorem live_indecomposable {q : C22ProjectiveRoot} {p : Masks}
    (h : Live q p) :
    IsRankIndecomposable (c22PhysicalProjectiveDecone q).centralRank (sites p) := by
  rintro ⟨A,B,ha,hb,hd,hu,hr⟩
  have hsum := Finset.card_union_of_disjoint hd
  rw [hu] at hsum
  have h₁ := Finset.card_pos.mpr ha
  have h₂ := Finset.card_pos.mpr hb
  have sa : A ⊆ sites p := by rw [← hu]; exact Finset.subset_union_left
  have sb : B ⊆ sites p := by rw [← hu]; exact Finset.subset_union_right
  have ra := live_independent h sa (by intro he; rw [he] at hsum; omega)
  have rb := live_independent h sb (by intro he; rw [he] at hsum; omega)
  rw [live_rank h,ra,rb] at hr
  rw [live_card h] at hsum
  omega

theorem live_no_coloop {q : C22ProjectiveRoot} {p : Masks}
    (h : Live q p) : C22CentralRankNoColoop q (sites p) :=
  (core_eq_iff h.2.1).mp ((bin_zero h.1).mp h.2.2)

theorem live_balance {q : C22ProjectiveRoot} {p : Masks}
    (h : Live q p) :
    (∑ i ∈ sites p, (c22PhysicalProjectiveDecone q).weight i) = 0 := by
  obtain ⟨h₁,h₂⟩ := mem_shape.mp (mem_squareMasks.mp h.1).1
  have hs := shore_size p.2
  rw [sites_balanced]
  omega

/-- The second support supplies flatness. No independent selection
of another square with the same bin is allowed. -/
theorem joint_dense {q : C22ProjectiveRoot} {p : Masks} (h : Joint q p) :
    IsDenseProperRankFlat (c22PhysicalProjectiveDecone q).centralRank 22 (sites p) := by
  have hn := live_no_coloop h.2
  rw [sites_other] at hn
  exact {
    nonempty := Finset.card_pos.mp (by rw [live_card h.1]; decide)
    proper := by rw [live_rank h.1]; decide
    flat := (c22Actual_rankFlat_iff_compl_noColoop q (sites p)).mpr hn
    indecomposable := live_indecomposable h.1
  }

/-- The equivalence precedes all numerical and normal inputs.
The forward direction works for every live pair; only the reverse
uses the central cap and the exclusion of positive diagonal bins. -/
theorem joint_iff {q : C22ProjectiveRoot}
    (hc : CentralCap q) (hd : NoPositiveDiagonal q) (p : Masks) :
    Joint q p ↔
      IsDenseProperRankFlat (c22PhysicalProjectiveDecone q).centralRank 22 (sites p) ∧
        (∑ i ∈ sites p, (c22PhysicalProjectiveDecone q).weight i) = 0 := by
  constructor
  · intro h
    exact ⟨joint_dense h,live_balance h.1⟩
  · rintro ⟨hf,hb⟩
    exact joint_of_cyclic hc hd
      ⟨hf.nonempty,hf.proper,hb,hf.flat,
        c22CentralRank_erase_eq_of_balanced_indecomposable q (sites p) hf.indecomposable hb⟩

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
