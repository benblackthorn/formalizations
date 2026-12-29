module

public import Order25GapPairBerezinInterpretation
public import Mathlib.LinearAlgebra.Eigenspace.Zero
import Order25GapPairLapRank
import Mathlib.Analysis.RCLike.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic.Abel

/-! Compute the full and dephased real fixed dimensions in the Fourier case. -/

public section
noncomputable section

namespace LegendrePairs.Order25.FifthCensus.GapPair.BerezinNorm

open Matrix Polynomial
open scoped ComplexOrder

private theorem angular_primary_unitary (A : GapData.EMatrix)
    (h : GapData.isButson A) :
    (GapData.angular A 1)ᴴ * GapData.angular A 1 = 1 := by
  let H := GapData.entries A
  let X := leftMatrix H
  let Y := rightMatrix H
  let c : ℂ := (5 : ℂ)⁻¹
  have hc : star c = c := by
    change starRingEnd ℂ ((5 : ℂ)⁻¹) = (5 : ℂ)⁻¹
    rw [map_inv₀,map_ofNat]
  have c25 : c*c = (25 : ℂ)⁻¹ := by norm_num [c]
  have normalize (M : Matrix Slot Slot ℂ) (hM : Mᴴ*M = (25 : ℂ) • 1) :
      (c • M)ᴴ * (c • M) = 1 := by
    rw [Matrix.conjTranspose_smul, hc, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hM, c25, smul_smul]
    norm_num
  have hg := physical_adjoint_mul A h
  have hX := normalize X hg.1
  have hY := normalize Y hg.2
  have hX' : (c • X) * (c • X)ᴴ = 1 := mul_eq_one_comm.mp hX
  have hU : GapData.angular A 1 = (c • X)ᴴ * (c • Y) := by
    rw [Matrix.conjTranspose_smul, hc, Matrix.smul_mul, Matrix.mul_smul, smul_smul, c25]
    symm
    simpa only [Units.val_one, one_mul] using scaled_cross_angular A 1
  rw [hU, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc
    _ = (c • Y)ᴴ * (((c • X) * (c • X)ᴴ) * (c • Y)) := by
      simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hX', Matrix.one_mul, hY]

private theorem unitary_shift_no_generalized {I : Type*} [Fintype I] [DecidableEq I]
    (U : Matrix I I ℂ) (hu : Uᴴ * U = 1) :
    Module.End.maxGenEigenspace U.mulVecLin 1 = (U.mulVecLin - LinearMap.id).ker := by
  let N : Matrix I I ℂ := U-1
  have hu' : U * Uᴴ = 1 := mul_eq_one_comm.mp hu
  have normal : Nᴴ*N = N*Nᴴ := by
    simp only [N, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.sub_mul,
      Matrix.mul_sub, hu, hu', Matrix.one_mul, Matrix.mul_one]
    abel
  have sameKer : N.mulVecLin.ker = Nᴴ.mulVecLin.ker := by
    calc
      _ = (Nᴴ*N).mulVecLin.ker :=
        (Matrix.ker_mulVecLin_conjTranspose_mul_self N).symm
      _ = (Nᴴᴴ*Nᴴ).mulVecLin.ker := by
        rw [Matrix.conjTranspose_conjTranspose, normal]
      _ = _ := Matrix.ker_mulVecLin_conjTranspose_mul_self Nᴴ
  let L := N.mulVecLin
  have Lread : L = U.mulVecLin - LinearMap.id := by
    apply LinearMap.ext
    intro v
    funext i
    change ((U-1) *ᵥ v) i = (U *ᵥ v) i - v i
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]; rfl
  have sq (v : I → ℂ) (hv : L (L v) = 0) : L v = 0 := by
    have e : L v ∈ N.mulVecLin.ker := hv
    rw [sameKer] at e
    have e' : v ∈ (Nᴴ*N).mulVecLin.ker := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_mul, LinearMap.comp_apply]
      exact e
    rwa [Matrix.ker_mulVecLin_conjTranspose_mul_self] at e'
  have descent (n : ℕ) (v : I → ℂ) (hv : (L^n) v = 0) : L v = 0 := by
    induction n generalizing v with
    | zero =>
        have e : v = 0 := by simpa using hv
        rw [e, map_zero]
    | succ n ih =>
        rw [pow_succ] at hv
        exact sq v (ih (L v) hv)
  ext v
  change v ∈ Module.End.genEigenspace U.mulVecLin 1 ⊤ ↔
    v ∈ (U.mulVecLin - LinearMap.id).ker
  rw [Module.End.mem_genEigenspace_top, one_smul]
  change (∃ n : ℕ, v ∈ ((U.mulVecLin - LinearMap.id)^n).ker) ↔ _
  rw [← Lread]
  constructor
  · rintro ⟨n,hn⟩
    exact descent n v hn
  · intro e
    exact ⟨1, by simpa only [pow_one] using e⟩

private theorem fourier_multiplicity_one :
    GapData.fourier.rootMultiplicity (1 : ℂ) = 145 := by
  let Q : Polynomial ℂ := X^4+X^3+X^2+X+1
  have evalQ : Q.eval 1 = 5 := by norm_num [Q]
  have factor : (X : Polynomial ℂ)^5-1 = (X-1)*Q := by
    dsimp [Q]
    ring
  have Qnz : Q^120 ≠ 0 := by
    intro h
    have e := congrArg (Polynomial.eval (1 : ℂ)) h
    rw [eval_pow, evalQ, eval_zero] at e
    exact (pow_ne_zero _ (by norm_num : (5 : ℂ) ≠ 0)) e
  have read : GapData.fourier = Q^120 * (X-C (1 : ℂ))^145 := by
    unfold GapData.fourier
    rw [factor, mul_pow, ← mul_assoc, ← pow_add, mul_comm]; simp
  have noRoot : ¬ (Q^120).IsRoot (1 : ℂ) := by
    change (Q^120).eval 1 ≠ 0
    rw [eval_pow, evalQ]
    norm_num
  rw [read, rootMultiplicity_mul_X_sub_C_pow Qnz, rootMultiplicity_eq_zero noRoot,
    zero_add]

/-- The printed Fourier polynomial forces the full complex fixed
dimension. This does not identify the 145-dimensional space with the
96-dimensional dephased one. -/
theorem primary_fourier_fixed_dimension (A : GapData.EMatrix)
    (h : GapData.isButson A)
    (hf : (GapData.angular A 1).charpoly = GapData.fourier) :
    Module.finrank ℂ ↥(fixedAt A 1) = 145 := by
  unfold fixedAt
  rw [← unitary_shift_no_generalized (GapData.angular A 1) (angular_primary_unitary A h),
    LinearMap.finrank_maxGenEigenspace_eq, Matrix.charpoly_mulVecLin, hf]
  exact fourier_multiplicity_one

/-- The full real dimension and the separately dephased dimension differ
by the literal two-axis gauge count 49. -/
theorem primary_fourier_real_dimensions (A : GapData.EMatrix)
    (h : GapData.isButson A)
    (hf : (GapData.angular A 1).charpoly = GapData.fourier) :
    fullDim Complex.ofRealHom (GapData.entries A) = 145 ∧
      GapData.defect ℝ A = 96 := by
  have full := (physical_fixed_space_interpretation A h).2.1.trans
    (primary_fourier_fixed_dimension A h hf)
  have cost : fullDim Complex.ofRealHom (GapData.entries A) =
      GapData.defect ℝ A + 49 :=
    Projected.Strips.cost_at_origin ℝ A h.2
  have e : GapData.defect ℝ A + 49 = 96 + 49 := cost.symm.trans full
  exact ⟨full, Nat.add_right_cancel e⟩

end LegendrePairs.Order25.FifthCensus.GapPair.BerezinNorm
end
