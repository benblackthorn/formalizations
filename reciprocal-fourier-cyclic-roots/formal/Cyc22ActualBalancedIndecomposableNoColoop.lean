module

public import Cyc22PhysicalProjectiveSimpleEssential
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

import Mathlib.LinearAlgebra.Dual.Basis

public section

/-! A balanced rank-indecomposable family of original C22 labels has no coloop. This is the
pointwise implication needed to send dense balanced flats to a cyclic-flat guard. It does not
assume rank 21, 22 incident labels, or a central 11+11 shape. No orbit coverage or counting is
asserted. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton

private theorem c22_labelledSpan_eq_span_image (q : C22ProjectiveRoot)
    (E : Finset FourierTag22) :
    labelledSpan ℂ (c22PhysicalProjectiveDecone q).form E =
      Submodule.span ℂ ((c22PhysicalProjectiveDecone q).form '' (E : Set FourierTag22)) :=
  congrArg (Submodule.span ℂ)
    (Set.image_eq_range (c22PhysicalProjectiveDecone q).form (E : Set FourierTag22)).symm

private theorem c22_labelledSpan_insert (q : C22ProjectiveRoot)
    (E : Finset FourierTag22) (i : FourierTag22) :
    labelledSpan ℂ (c22PhysicalProjectiveDecone q).form (insert i E) =
      labelledSpan ℂ (c22PhysicalProjectiveDecone q).form E ⊔
        Submodule.span ℂ ({(c22PhysicalProjectiveDecone q).form i} : Set C22ProjectiveForm) := by
  rw [c22_labelledSpan_eq_span_image q (insert i E), Finset.coe_insert, Set.image_insert_eq,
    Submodule.span_insert, c22_labelledSpan_eq_span_image q E, sup_comm]

/-- A balanced set containing an actual label is not that singleton. -/
theorem c22Actual_balanced_erase_nonempty (q : C22ProjectiveRoot) (E : Finset FourierTag22)
    (hBalance : (∑ j ∈ E, (c22PhysicalProjectiveDecone q).weight j) = 0)
    (i : FourierTag22) (hi : i ∈ E) : (E.erase i).Nonempty := by
  by_contra h
  have hEmpty : E.erase i = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
  have hE : ({i} : Finset FourierTag22) = E := by
    simpa only [hEmpty, Finset.insert_empty] using Finset.insert_erase hi
  have hw : (c22PhysicalProjectiveDecone q).weight i = 0 := by
    simpa only [← hE, Finset.sum_singleton] using hBalance
  exact c22PhysicalProjective_weight_ne_zero q i hw

/-- Deleting any selected original label leaves the central rank unchanged.
The indecomposable field of an actual dense proper flat is sufficient. -/
theorem c22CentralRank_erase_eq_of_balanced_indecomposable (q : C22ProjectiveRoot)
    (E : Finset FourierTag22)
    (hInd : IsRankIndecomposable (c22PhysicalProjectiveDecone q).centralRank E)
    (hBalance : (∑ j ∈ E, (c22PhysicalProjectiveDecone q).weight j) = 0)
    (i : FourierTag22) (hi : i ∈ E) :
    (c22PhysicalProjectiveDecone q).centralRank (E.erase i) =
      (c22PhysicalProjectiveDecone q).centralRank E := by
  let D := c22PhysicalProjectiveDecone q
  let P := labelledSpan ℂ D.form (E.erase i)
  let : Module.Finite ℂ C22ProjectiveForm :=
    Module.Finite.of_basis ((Pi.basisFun ℂ (Fin 22)).dualBasis)
  have hSpan : labelledSpan ℂ D.form E =
      P ⊔ Submodule.span ℂ ({D.form i} : Set C22ProjectiveForm) := by
    simpa only [Finset.insert_erase hi] using c22_labelledSpan_insert q (E.erase i) i
  by_cases hMem : D.form i ∈ P
  · have hLe : Submodule.span ℂ ({D.form i} : Set C22ProjectiveForm) ≤ P :=
      (Submodule.span_singleton_le_iff_mem _ _).mpr hMem
    have hEq : labelledSpan ℂ D.form E = P := hSpan.trans (sup_eq_left.mpr hLe)
    exact congrArg (fun W : Submodule ℂ C22ProjectiveForm => Module.finrank ℂ W) hEq.symm
  · have hOne : D.centralRank ({i} : Finset FourierTag22) = 1 := by
      change Module.finrank ℂ (labelledSpan ℂ D.form ({i} : Finset FourierTag22)) = 1
      rw [c22_labelledSpan_eq_span_image q ({i} : Finset FourierTag22), Finset.coe_singleton,
        Set.image_singleton]
      exact finrank_span_singleton (c22PhysicalProjective_form_ne_zero q i)
    have hAdd : D.centralRank E = D.centralRank (E.erase i) + D.centralRank {i} := by
      calc
        _ = Module.finrank ℂ ↥(P ⊔ Submodule.span ℂ ({D.form i} : Set C22ProjectiveForm)) :=
          congrArg (fun W : Submodule ℂ C22ProjectiveForm => Module.finrank ℂ W) hSpan
        _ = Module.finrank ℂ P + 1 := Submodule.finrank_sup_span_singleton hMem
        _ = _ := by rw [hOne]; rfl
    have hDis : Disjoint (E.erase i) ({i} : Finset FourierTag22) := by
      refine Finset.disjoint_left.mpr ?_
      intro j hj hji
      exact (Finset.mem_erase.mp hj).1 (Finset.mem_singleton.mp hji)
    have hUnion : E.erase i ∪ ({i} : Finset FourierTag22) = E := by
      ext j
      by_cases hji : j = i
      · subst j
        simp [hi]
      · simp [hji]
    exact (hInd ⟨E.erase i, {i}, c22Actual_balanced_erase_nonempty q E hBalance i hi,
      Finset.singleton_nonempty i, hDis, hUnion, hAdd⟩).elim

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
