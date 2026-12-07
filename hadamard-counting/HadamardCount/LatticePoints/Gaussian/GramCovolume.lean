/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Statements.LatticePoints
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Covolume in the span, and Gram determinants

For a basis `b` of the space, the volume of the fundamental parallelepiped of `b` is
positive and its square is the Gram determinant of `b`. So `WeaklyStableGram D L`, `D > 0`
and a lower bound `D^(2k)` on the Gram determinant of every family of `k` vectors of `L`
with positive Gram determinant, is equivalent to `D > 0` together with the covolume form
`CovolumeLowerBound L D`: every basis of a subspace made of `k` vectors of `L` spans a
lattice of covolume at least `D^k` in that subspace (`subspaceCovolume`).
-/

public section

noncomputable section
open Set Module MeasureTheory
open scoped InnerProductSpace BigOperators
namespace HadamardCount.LatticePoints
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A family with positive Gram determinant is linearly independent. -/
theorem basis_independent_of_det_pos {k:ℕ} (u:Fin k→E)
    (hp:0<(Matrix.gram ℝ u).det) : LinearIndependent ℝ u := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let G:=Matrix.gram ℝ u
  have hind:LinearIndependent ℝ G.row :=
    Matrix.linearIndependent_rows_of_det_ne_zero (A:=G) hp.ne'
  apply Fintype.linearIndependent_iff.mp hind c
  funext j
  have he := congrArg (fun x:E => ⟪x,u j⟫_ℝ) hc
  simpa only [Finset.sum_apply,Pi.smul_apply,Matrix.row_def,G,Matrix.gram_apply,
    smul_eq_mul,sum_inner,real_inner_smul_left,inner_zero_left,Pi.zero_apply] using he

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The Gram determinant of a basis `b` is the square of the volume of its fundamental
parallelepiped, which is positive. -/
theorem basis_gram_det_eq_covolume_sq {k:ℕ} (b:Basis (Fin k) ℝ E) :
    (Matrix.gram ℝ b).det = (volume.real (ZSpan.fundamentalDomain b))^2 ∧
      0 < volume.real (ZSpan.fundamentalDomain b) := by
  classical
  have hk : finrank ℝ E=k := by simpa only [Fintype.card_fin] using finrank_eq_card_basis b
  let O := (stdOrthonormalBasis ℝ E).reindex (finCongr hk)
  let A := O.toBasis.toMatrix b
  let C := b.toMatrix O.toBasis
  have gram : Matrix.gram ℝ b=A.transpose*A := by
    ext i j
    change ⟪b i,b j⟫_ℝ=_
    rw [Matrix.mul_apply,←O.sum_inner_mul_inner (b i) (b j)]
    apply Finset.sum_congr rfl; intro q _
    change ⟪b i,O q⟫_ℝ * ⟪O q,b j⟫_ℝ = (O.toBasis.repr (b i) q)*(O.toBasis.repr (b j) q)
    rw [O.coe_toBasis_repr_apply,O.coe_toBasis_repr_apply,O.repr_apply_apply,O.repr_apply_apply]
    rw [real_inner_comm (O q) (b i)]
  have ha : C.det*A.det=1 := by
    rw [←Matrix.det_mul,show C*A=1 by dsimp only [C,A]; rw [Basis.toMatrix_mul_toMatrix,
      Basis.toMatrix_self],Matrix.det_one]
  have hAn : A.det≠0 := by intro h; rw [h,mul_zero] at ha; exact zero_ne_one ha
  have hO : volume (ZSpan.fundamentalDomain O.toBasis)=1 :=
    (measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped O.toBasis volume)).trans
      O.volume_parallelepiped
  have hvol : volume.real (ZSpan.fundamentalDomain b)=|A.det| := by
    change (volume (ZSpan.fundamentalDomain b)).toReal=_
    rw [ZSpan.measure_fundamentalDomain b volume O.toBasis,hO,mul_one,Basis.det_apply,
      ENNReal.toReal_ofReal (abs_nonneg _)]
  rw [hvol,gram,Matrix.det_mul,Matrix.det_transpose,sq_abs,sq]
  exact ⟨rfl,abs_pos.mpr hAn⟩

omit [MeasurableSpace E] [BorelSpace E] in
/-- `WeaklyStableGram D L` holds if and only if `D > 0` and every basis of a subspace made of
`k` vectors of `L` spans a lattice of covolume at least `D^k` in that subspace
(`CovolumeLowerBound L D`). -/
theorem weaklyStableGram_iff_covolumeLowerBound (D:ℝ) (L:Submodule ℤ E) :
    WeaklyStableGram D L ↔ 0<D ∧ CovolumeLowerBound L D := by
  have heq (k:ℕ) : D^(2*k)=(D^k)^2 := by rw [Nat.mul_comm 2 k, pow_mul]
  constructor
  · rintro ⟨hD,H⟩
    refine ⟨hD,fun V k b hb => ?_⟩
    let : MeasurableSpace V:=borel _
    have : BorelSpace V:=⟨rfl⟩
    change D^k≤volume.real (ZSpan.fundamentalDomain b)
    obtain ⟨he,hpos⟩ := basis_gram_det_eq_covolume_sq b
    have hl : 0<(Matrix.gram ℝ (fun i=>(b i:E))).det := (he.symm ▸ sq_pos_of_pos hpos)
    have hm := H k (fun i=>(b i:E)) hb hl
    rw [heq] at hm
    change (D^k)^2≤(Matrix.gram ℝ (fun i=> b i)).det at hm
    rw [he] at hm
    nlinarith [pow_nonneg hD.le k]
  · rintro ⟨hD,H⟩
    refine ⟨hD,fun k u hu hpos => ?_⟩
    rw [heq]
    let hi:=basis_independent_of_det_pos u hpos
    let V:=Submodule.span ℝ (Set.range u)
    let b:=Basis.span hi
    let : MeasurableSpace V:=borel _
    have : BorelSpace V:=⟨rfl⟩
    have ha (i:Fin k) : ((b i : V):E)=u i := congrArg Subtype.val (Basis.span_apply hi i)
    have hb (i:Fin k) : ((b i : V):E)∈L := (ha i).symm ▸ hu i
    have hvol : D^k≤volume.real (ZSpan.fundamentalDomain b) := H V k b hb
    have hgram : Matrix.gram ℝ u=Matrix.gram ℝ b := by
      ext i j; change ⟪u i,u j⟫_ℝ=⟪(b i:E),(b j:E)⟫_ℝ; rw [ha i,ha j]
    rw [hgram,(basis_gram_det_eq_covolume_sq b).1]
    exact pow_le_pow_left₀ (pow_nonneg hD.le k) hvol 2

end HadamardCount.LatticePoints
