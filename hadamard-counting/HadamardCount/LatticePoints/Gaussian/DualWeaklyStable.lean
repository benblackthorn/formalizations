/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Statements.LatticePoints
public import HadamardCount.LatticePoints.Gaussian.LatticeProjection
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Lattices whose dual is weakly stable

Facts about `DualWeaklyStable L`: every family of vectors with integer inner products
against `L` and positive Gram determinant has Gram determinant at least one. The property
passes to the projection of `L` onto the orthogonal complement of a subspace, and a lattice
of full rank with this property has covolume at most one.
-/

public section

noncomputable section
open Set Module MeasureTheory
open scoped InnerProductSpace BigOperators
namespace HadamardCount.LatticePoints
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The property passes to the projection of `L` onto `Vᗮ`. -/
theorem DualWeaklyStable.project [FiniteDimensional ℝ E] {L:Submodule ℤ E} (h:DualWeaklyStable L)
    (V:Submodule ℝ E) : DualWeaklyStable (projectedLattice L V) := by
  intro k u hpair hdet
  apply h k (fun i => (u i:E)) _ hdet
  intro i z hz
  obtain ⟨m,hm⟩ := hpair i (residualProjection V z) ⟨z,hz,rfl⟩
  exact ⟨m,(inner_residualProjection V _ _).symm.trans hm⟩

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {n:ℕ}

private theorem dualWeaklyStable_covolume_onb (b:Basis (Fin n) ℝ E)
    (O:OrthonormalBasis (Fin n) ℝ E)
    (h : DualWeaklyStable (Submodule.span ℤ (Set.range b))) :
    volume (ZSpan.fundamentalDomain b) ≤ 1 := by
  classical
  let C := b.toMatrix O.toBasis
  let A := O.toBasis.toMatrix b
  have hCA : C*A=1 := by dsimp only [C,A]; rw [Basis.toMatrix_mul_toMatrix,Basis.toMatrix_self]
  let u : Fin n→E := fun i => ∑ j, C i j • O j
  have hpair i j : ⟪u i,b j⟫_ℝ = (1:Matrix (Fin n) (Fin n) ℝ) i j := by
    rw [←hCA,Matrix.mul_apply]
    simp only [u,sum_inner,real_inner_smul_left]
    apply Finset.sum_congr rfl
    intro p _
    change C i p*⟪O p,b j⟫_ℝ = C i p*(O.toBasis.repr (b j) p)
    rw [O.coe_toBasis_repr_apply,O.repr_apply_apply]
  have hInt (i:Fin n) (z:E) (hz:z∈Submodule.span ℤ (Set.range b)) : ∃m:ℤ,
    ⟪u i,z⟫_ℝ=(m:ℝ) := by
    obtain ⟨w,rfl⟩ := (show z∈Set.range (basisIntegerMap b.equivFunL.symm)
      from (range_basisIntegerMap b).symm ▸ hz)
    refine ⟨w i,?_⟩
    change ⟪u i,b.equivFun.symm (fun k => (w k:ℝ))⟫_ℝ=_
    simp [Basis.equivFun_symm_apply,inner_sum,real_inner_smul_right,hpair,Matrix.one_apply]
  have huO i j : ⟪u i,O j⟫_ℝ = C i j := by
    have hO := orthonormal_iff_ite.mp O.orthonormal
    simp [u,sum_inner,real_inner_smul_left,hO]
  have hgram : Matrix.gram ℝ u=C*C.transpose := by
    ext i j
    change ⟪u i,∑ k,C j k • O k⟫_ℝ=_
    rw [inner_sum,Matrix.mul_apply]
    simp only [real_inner_smul_right,huO,Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hdet : C.det*A.det=1 := by
    simpa only [Matrix.det_mul,Matrix.det_one] using congrArg Matrix.det hCA
  have hC0 : C.det≠0 := by intro he; rw [he,zero_mul] at hdet; norm_num at hdet
  have hG : (Matrix.gram ℝ u).det = C.det^2 := by
    rw [hgram,Matrix.det_mul,Matrix.det_transpose,sq]
  have hau := h n u hInt (hG.symm ▸ sq_pos_of_ne_zero hC0)
  rw [hG,←sq_abs C.det] at hau
  have hC : 1≤|C.det| := by nlinarith [abs_nonneg C.det]
  have hA : |A.det|≤1 := by
    have ha := congrArg abs hdet
    rw [abs_mul,abs_one] at ha
    calc
      _ ≤ |C.det| * |A.det| := le_mul_of_one_le_left (abs_nonneg _) hC
      _ = _ := ha
  have hvol : volume (ZSpan.fundamentalDomain O.toBasis)=1 :=
    (measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped O.toBasis volume)).trans
      O.volume_parallelepiped
  rw [ZSpan.measure_fundamentalDomain b volume O.toBasis,hvol,mul_one,Basis.det_apply]
  exact (ENNReal.ofReal_le_one).mpr hA

/-- A lattice of full rank, spanned by a basis `b` of `E`, whose dual is weakly stable has
covolume at most one. -/
theorem dualWeaklyStable_covolume (b:Basis (Fin n) ℝ E)
    (h : DualWeaklyStable (Submodule.span ℤ (Set.range b))) :
    volume (ZSpan.fundamentalDomain b)≤1 := by
  have heq : finrank ℝ E=n := by simpa only [Fintype.card_fin] using finrank_eq_card_basis b
  exact dualWeaklyStable_covolume_onb b ((stdOrthonormalBasis ℝ E).reindex (finCongr heq)) h

end HadamardCount.LatticePoints
