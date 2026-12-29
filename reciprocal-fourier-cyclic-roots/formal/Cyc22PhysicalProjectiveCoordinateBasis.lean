module

public import Cyc22PhysicalProjectiveDeconeAdapter
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-! The original C22 coordinate forms give a dual basis and a vertex of x₀ = 1. -/

public section
noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton

theorem c22PhysicalProjective_coordinate_is_projection (q : C22ProjectiveRoot) (a : Fin 22) :
    (c22PhysicalProjectiveDecone q).form (Sum.inl a) =
      (LinearMap.proj a : C22ProjectiveForm) := by
  apply LinearMap.ext
  intro x
  change (c22PhysicalProjectiveDecone q).form (Sum.inl a) x = x a
  have hTag (b : Fin 22) :
      taggedColumn22 q.val (Sum.inl a) b = if b = a then 1 else 0 :=
    (c22PhysicalProjective_coefficient q (Sum.inl a) b).symm.trans
      (c22PhysicalProjective_coordinateCoefficient q a b)
  calc
    _ = ∑ b : Fin 22, taggedColumn22 q.val (Sum.inl a) b * x b :=
      c22PhysicalForm_apply q (Sum.inl a) x
    _ = taggedColumn22 q.val (Sum.inl a) a * x a := by
      refine Finset.sum_eq_single a ?_ ?_
      · intro b _ hba
        rw [hTag b, ite_eq_right hba, zero_mul]
      · intro h
        exact (h (Finset.mem_univ a)).elim
    _ = x a := by rw [hTag a, ite_eq_left rfl, one_mul]

theorem c22PhysicalProjective_full_centralRank (q : C22ProjectiveRoot) :
    (c22PhysicalProjectiveDecone q).centralRank Finset.univ = Fintype.card (Fin 22) := by
  let b : Module.Basis (Fin 22) ℂ C22ProjectiveForm := (Pi.basisFun ℂ (Fin 22)).dualBasis
  have hb (a : Fin 22) : b a = (c22PhysicalProjectiveDecone q).form (Sum.inl a) := by
    apply LinearMap.ext
    intro x
    calc
      b a x = x a := by
        change (Pi.basisFun ℂ (Fin 22)).dualBasis a x = x a
        rw [Module.Basis.dualBasis_apply, Pi.basisFun_repr]
      _ = _ := (congrArg (fun ell : C22ProjectiveForm => ell x)
        (c22PhysicalProjective_coordinate_is_projection q a)).symm
  have hspan : labelledSpan ℂ (c22PhysicalProjectiveDecone q).form
      (Finset.univ : Finset FourierTag22) = ⊤ := by
    apply (Submodule.eq_top_iff_forall_basis_mem b).2
    intro a
    rw [hb a]
    unfold labelledSpan
    exact Submodule.subset_span ⟨⟨Sum.inl a, Finset.mem_univ _⟩, rfl⟩
  calc
    _ = Module.finrank ℂ C22ProjectiveForm := by
      rw [ProjectiveDeconeData.centralRank, hspan, finrank_top]
    _ = _ := Module.finrank_eq_card_basis b

theorem c22PhysicalProjective_full_centralRank_eq_22 (q : C22ProjectiveRoot) :
    (c22PhysicalProjectiveDecone q).centralRank Finset.univ = 22 := by
  simpa only [Fintype.card_fin] using c22PhysicalProjective_full_centralRank q

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
