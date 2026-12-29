module

public import BHT1SpectrumBound
public import Mathlib.Algebra.Star.Unitary
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.Matrix.Mul

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Data.Multiset.Fintype
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

public section

/- Multiplicities are carried by the type of the multiset of roots,
   not by its support. The L² operator norm is only for the spectrum. -/
namespace Butson.TensorScale

open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem phase_of_unitary (A : Matrix ι ι ℂ) (hu : A ∈ unitary (Matrix ι ι ℂ))
    (fixed : ∃ v : ι → ℂ, v ≠ 0 ∧ A.mulVec v = v)
    {q : ℕ} (hq : 0 < q) (order : A.det^q = 1) :
    PhaseBound (phaseConstant (Fintype.card ι) q) (A.trace / (Fintype.card ι : ℂ)) := by
  classical
  obtain ⟨x,nx,fx⟩ := fixed
  have e : Module.End.HasEigenvector A.mulVecLin (1 : ℂ) x := by
    rw [Module.End.hasEigenvector_iff,Module.End.mem_eigenspace_iff,
      one_smul,Matrix.mulVecLin_apply]
    exact ⟨fx,nx⟩
  have one := (Module.End.hasEigenvalue_of_hasEigenvector e).mem_spectrum
  rw [Matrix.spectrum_mulVecLin] at one
  let s := A.charpoly.roots
  let ev : s → ℂ := fun i => (i : ℂ)
  have key : (Finset.univ : Finset s).val.map ev = s := Multiset.map_univ_coe s
  have card : Fintype.card s = Fintype.card ι := by
    rw [Multiset.card_coe]
    exact (IsAlgClosed.splits A.charpoly).natDegree_eq_card_roots.symm.trans
      A.charpoly_natDegree_eq_dim
  have spec (w : ℂ) : w ∈ spectrum ℂ A ↔ w ∈ s :=
    Matrix.mem_spectrum_iff_isRoot_charpoly.trans
      (Polynomial.mem_roots A.charpoly_monic.ne_zero).symm
  have unit (i : s) : ‖ev i‖ = 1 :=
    spectrum.norm_eq_one_of_unitary hu ((spec (ev i)).mpr Multiset.coe_mem)
  have root : (1 : ℂ) ∈ (Finset.univ : Finset s).val.map ev := by
    rw [key]
    exact (spec 1).mp one
  obtain ⟨j,_,hj⟩ := Multiset.mem_map.mp root
  have pos : 0 < Fintype.card ι := by
    rw [← card]
    exact Fintype.card_pos_iff.mpr ⟨j⟩
  have det : (∏ i, ev i) = A.det :=
    (congrArg Multiset.prod key).trans A.det_eq_prod_roots_charpoly.symm
  have tr : (∑ i, ev i) = A.trace :=
    (congrArg Multiset.sum key).trans A.trace_eq_sum_roots_charpoly.symm
  have mean : (∑ i, ev i) =
      (Fintype.card s : ℂ) * (A.trace / (Fintype.card ι : ℂ)) := by
    rw [tr,card,mul_comm,div_mul_cancel₀ _ (by exact_mod_cast pos.ne')]
  have ans := phase_of_spectrum ev unit ⟨j,hj⟩ hq (by rw [det]; exact order) mean
  rw [card] at ans
  exact ans

end Butson.TensorScale
