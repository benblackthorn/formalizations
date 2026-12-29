module

import Cyc22PhysicalProjectiveCoordinateBasis
public import Cyc22ActualComplementFlatNoColoop
public import Cyc22PhysicalProjectiveSimpleEssential
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

/-! Same-label complement of an actual nonempty proper balanced C22 cyclic flat. The cyclic-flat
condition here is exactly flat and no coloop, not rank-indecomposability. Nonemptiness matters:
the complement of the empty set is the all-label set. No small-band exclusion or midpoint bound.
-/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton

/-- Nonempty rank flat of rank below twenty-two with zero weight and no coloop. -/
structure C22ActualProperBalancedCyclicFlat (q : C22ProjectiveRoot)
    (E : Finset FourierTag22) : Prop where
  nonempty : E.Nonempty
  proper : (c22PhysicalProjectiveDecone q).centralRank E < 22
  balanced : (∑ i ∈ E, (c22PhysicalProjectiveDecone q).weight i) = 0
  flat : IsLabelRankFlat (c22PhysicalProjectiveDecone q).centralRank E
  noColoop : C22CentralRankNoColoop q E

theorem C22ActualProperBalancedCyclicFlat.compl {q : C22ProjectiveRoot} {E : Finset FourierTag22}
    (h : C22ActualProperBalancedCyclicFlat q E) : C22ActualProperBalancedCyclicFlat q Eᶜ := by
  let D := c22PhysicalProjectiveDecone q
  have hNonempty : (Eᶜ).Nonempty := by
    refine Finset.ne_empty_iff_nonempty.mp ?_
    intro hEmpty
    have hAll : E = Finset.univ := by
      simpa only [compl_compl, Finset.compl_empty] using
        congrArg (fun F : Finset FourierTag22 => Fᶜ) hEmpty
    have hBad : (22 : ℕ) < 22 := by
      simpa only [hAll, c22PhysicalProjective_full_centralRank_eq_22 q] using h.proper
    exact (Nat.lt_irrefl _) hBad
  obtain ⟨i, hi⟩ := h.nonempty
  have hDel : D.centralRank (E.erase i) = D.centralRank E := h.noColoop i hi
  have hDelBound : D.centralRank (E.erase i) ≤ (E.erase i).card :=
    (finrank_range_le_card (R := ℂ) (fun j : ↥(E.erase i) => D.form j.val)).trans_eq
      (Fintype.card_coe (E.erase i))
  have hCard := Finset.card_erase_of_mem hi
  have hPos := Finset.card_pos.mpr h.nonempty
  have hDual : D.centralRank E + 22 = D.centralRank Eᶜ + E.card :=
    c22Actual_centralRank_add_order_eq_compl_add_card q E
  have hProper : D.centralRank Eᶜ < 22 := by omega
  have hOriginal : (∑ i ∈ E, D.weight i) = 0 := h.balanced
  have hTotal : (∑ i : FourierTag22, D.weight i) = 0 := c22PhysicalProjective_weight_sum_zero q
  have hBalanced : (∑ i ∈ Eᶜ, D.weight i) = 0 := by
    simpa only [hOriginal, zero_add, hTotal] using Finset.sum_add_sum_compl E D.weight
  obtain ⟨hFlat, hNoColoop⟩ :=
    (c22Actual_rankFlat_noColoop_compl_iff q E).mpr ⟨h.flat, h.noColoop⟩
  exact ⟨hNonempty, hProper, hBalanced, hFlat, hNoColoop⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
