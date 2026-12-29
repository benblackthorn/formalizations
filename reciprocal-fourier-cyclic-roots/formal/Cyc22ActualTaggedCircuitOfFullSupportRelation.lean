module

import Cyc22ActualPureFourierFlatParityClosure
import Cyc22ActualTaggedCircuitOfHighRankCyclicFlat
public import Cyc22PhysicalProjectiveDeconeAdapter
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Pointwise circuit receiver on the actual C22 labelled forms. Use a supplied relation with a
nonzero coefficient to delete that literal label without changing the span. A rank-21 lower
bound on a supplied 22-label set and full support make the proper subsets independent. -/

public section
noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton

/-- The original tag at a nonzero relation coefficient is not a coloop. -/
theorem c22CentralRank_erase_eq_of_nonzero_relationCoeff (q : C22ProjectiveRoot)
    (E : Finset FourierTag22) (i : ↥E) (c : ↥E → ℂ) (hci : c i ≠ 0)
    (hRel : (∑ j : ↥E, c j • (c22PhysicalProjectiveDecone q).form j.val) = 0) :
    (c22PhysicalProjectiveDecone q).centralRank (E.erase i.val) =
      (c22PhysicalProjectiveDecone q).centralRank E := by
  let D := c22PhysicalProjectiveDecone q
  let P := labelledSpan ℂ D.form (E.erase i.val)
  let rest : C22ProjectiveForm := ∑ j ∈ (Finset.univ : Finset ↥E).erase i, c j • D.form j.val
  have hRest : rest ∈ P := by
    apply P.sum_mem
    intro j hj
    have hji : j.val ≠ i.val := fun he => (Finset.mem_erase.mp hj).1 (Subtype.ext he)
    exact P.smul_mem (c j)
      (c22_form_in_selected_span_for_pureClosure q _ _ (Finset.mem_erase.mpr ⟨hji, j.property⟩))
  have hSplit : rest + c i • D.form i.val = 0 :=
    (Finset.sum_erase_add (Finset.univ : Finset ↥E)
      (fun j : ↥E => c j • D.form j.val) (Finset.mem_univ i)).trans hRel
  have hScale : c i • D.form i.val ∈ P := by
    rw [eq_neg_of_add_eq_zero_right hSplit]
    exact P.neg_mem hRest
  have hAt : D.form i.val ∈ P := (Submodule.smul_mem_iff P hci).mp hScale
  have hle : labelledSpan ℂ D.form E ≤ P := by
    unfold labelledSpan
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    by_cases hj : j.val = i.val
    · change D.form j.val ∈ P
      rw [hj]
      exact hAt
    · exact c22_form_in_selected_span_for_pureClosure q _ _ (Finset.mem_erase.mpr ⟨hj, j.property⟩)
  have hEq : labelledSpan ℂ D.form E = P :=
    le_antisymm hle (labelledSpan_mono ℂ D.form (Finset.erase_subset i.val E))
  exact congrArg (fun S : Submodule ℂ C22ProjectiveForm => Module.finrank ℂ S) hEq.symm

private theorem c22_centralRank_le_card (q : C22ProjectiveRoot) (S : Finset FourierTag22) :
    (c22PhysicalProjectiveDecone q).centralRank S ≤ S.card :=
  (finrank_range_le_card (R := ℂ)
    (fun i : ↥S => (c22PhysicalProjectiveDecone q).form i.val)).trans_eq
    (Fintype.card_coe S)

/-- Rank and circuit clauses for one supplied literal 22-label row. -/
theorem c22CentralRank_circuit_of_rank21_le_of_full_support_relation
    (q : C22ProjectiveRoot) (E : Finset FourierTag22)
    (hSize : E.card = 22) (hRank : 21 ≤ (c22PhysicalProjectiveDecone q).centralRank E)
    (c : ↥E → ℂ) (hSupport : ∀ j, c j ≠ 0)
    (hRel : (∑ j : ↥E, c j • (c22PhysicalProjectiveDecone q).form j.val) = 0) :
    (c22PhysicalProjectiveDecone q).centralRank E = 21 ∧
      (c22PhysicalProjectiveDecone q).centralRank E < E.card ∧
      ∀ F : Finset FourierTag22, F ⊆ E → F ≠ E →
        (c22PhysicalProjectiveDecone q).centralRank F = F.card := by
  let D := c22PhysicalProjectiveDecone q
  have hErase (i : ↥E) : D.centralRank (E.erase i.val) = D.centralRank E :=
    c22CentralRank_erase_eq_of_nonzero_relationCoeff q E i c (hSupport i) hRel
  have hCard (i : ↥E) : (E.erase i.val).card = 21 := by
    rw [Finset.card_erase_of_mem i.property, hSize]
  have hNonempty : E.Nonempty := Finset.card_pos.mp (by
    simpa only [hSize] using (show (0 : ℕ) < 22 from by decide))
  obtain ⟨i, hi⟩ := hNonempty
  have hEq : D.centralRank E = 21 := by
    refine le_antisymm ?_ hRank
    calc
      _ = D.centralRank (E.erase i) := (hErase ⟨i, hi⟩).symm
      _ ≤ (E.erase i).card := c22_centralRank_le_card q _
      _ = 21 := hCard ⟨i, hi⟩
  refine ⟨hEq, ?_, ?_⟩
  · change D.centralRank E < E.card
    simpa only [hEq, hSize] using (show (21 : ℕ) < 22 from by decide)
  · intro F hSub hne
    have hNot : ¬ E ⊆ F := fun h => hne (Finset.Subset.antisymm hSub h)
    obtain ⟨a, haE, haF⟩ := Finset.not_subset.mp hNot
    have hDel : D.centralRank (E.erase a) = (E.erase a).card :=
      (hErase ⟨a, haE⟩).trans (hEq.trans (hCard ⟨a, haE⟩).symm)
    let inc : ↥F → ↥(E.erase a) := fun j =>
      ⟨j.val, Finset.mem_erase.mpr ⟨fun he => haF (he ▸ j.property), hSub j.property⟩⟩
    have hInc : Function.Injective inc := by
      intro j k he
      apply Subtype.ext
      exact congrArg (fun x : ↥(E.erase a) => x.val) he
    have hInd : LinearIndependent ℂ (fun i : ↥F => D.form i.val) :=
      (c22Actual_independent_of_maximal_centralRank q (E.erase a) hDel).comp inc hInc
    exact (finrank_span_eq_card hInd).trans (Fintype.card_coe F)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
