module

public import Order25PrintedExceptionalSpectrumStatement
import Order25PrintedExceptionalCycleAddress
import Order25CycleRotationCharpoly
import Order25GapPairCharpoly
import Order25GapPairAngular
import Order25GapPairOrdinaryAngular
import Order25GapPairLapAngular
import Order25LinesTone
import Mathlib.Algebra.Field.ZMod

/-! Evaluate the characteristic polynomials and show the effect of splitting a ten-cycle. -/

public section
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapData

open Polynomial
open ExceptionalSpectrum
open scoped Classical
open LegendrePairs.Order25.Lines (tone_zero)
attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

private def rawPull : GapPair.Spectral.Mat :=
  Matrix.of fun i j => if j=literalStep i then 1 else 0

private def flattenMode : GapPair.Modes ≃ₗ[ℂ] GapPair.Spectral.Vector where
  toFun x := fun z => x z.1 z.2
  invFun x := fun a p => x (a,p)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def primaryFrame : GapPair.Spectral.Vector ≃ₗ[ℂ] GapPair.Spectral.Vector :=
  GapPair.Spectral.unroll.trans (GapPair.frame.symm.trans flattenMode)

private theorem raw_pull_apply (x : GapPair.Spectral.Vector) (i : Grid) :
    GapPair.Spectral.action rawPull x i=x (literalStep i) := by
  classical
  change (∑ j : Grid, (if j=literalStep i then 1 else 0)*x j)=_
  rw [Finset.sum_eq_single (literalStep i)]
  · simp
  · intro j _ h
    simp [h]
  · simp

private theorem literal_unweighted_step (x : GapPair.Modes) (z : Grid) :
    GapPair.packed false 1 x z.1 z.2=x (literalStep z).1 (literalStep z).2 := by
  rcases z with ⟨⟨s,k⟩,⟨p,r⟩⟩
  simp only [GapPair.packed,GapPair.dest,GapPair.inFreq,literalStep,
    inv_one,one_mul,show GapPair.tilt false=0 by rfl,mul_zero,zero_mul,neg_zero,tone_zero]
  rw [show k+p-k=p by ring]

private theorem primary_mate_raw :
    (GapPair.Spectral.kernel false 1).charpoly=rawPull.charpoly := by
  apply GapPair.Spectral.transfer _ _ primaryFrame
  intro x
  funext z
  change GapPair.pack (GapPair.Spectral.unroll
      (GapPair.Spectral.action (GapPair.Spectral.kernel false 1) x)) z.1 z.2 =
    GapPair.Spectral.action rawPull (fun y => GapPair.pack (GapPair.Spectral.unroll x) y.1 y.2) z
  rw [GapPair.Spectral.applied,GapPair.packed_read false 1 one_ne_zero,raw_pull_apply]
  exact literal_unweighted_step (GapPair.pack (GapPair.Spectral.unroll x)) z

private def rotMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => if j=finRotate n i then 1 else 0

private def singleBlocks : Matrix (Fin 1 × Axis) (Fin 1 × Axis) ℂ :=
  Matrix.blockDiagonal (fun _ : Axis => (1 : Matrix (Fin 1) (Fin 1) ℂ))

private def fiveBlocks : Matrix (Fin 5 × FiveTag) (Fin 5 × FiveTag) ℂ :=
  Matrix.blockDiagonal (fun _ : FiveTag => rotMatrix 5)

private def tenBlocks : Matrix (Fin 10 × TenTag) (Fin 10 × TenTag) ℂ :=
  Matrix.blockDiagonal (fun _ : TenTag => rotMatrix 10)

private def cycleModel : Matrix CycleState CycleState ℂ :=
  Matrix.fromBlocks singleBlocks 0 0 (Matrix.fromBlocks fiveBlocks 0 0 tenBlocks)

private theorem cycle_model_entry (i j : CycleState) :
    cycleModel i j = if j=cycleStep i then 1 else 0 := by
  rcases i with ⟨i,t⟩ | ⟨i,t⟩ | ⟨i,t⟩ <;> rcases j with ⟨j,u⟩ | ⟨j,u⟩ | ⟨j,u⟩
  · have h : j=i := Subsingleton.elim _ _
    subst j
    by_cases e : u=t
    · subst u
      simp [cycleModel,singleBlocks,cycleStep,Matrix.blockDiagonal_apply,Matrix.fromBlocks_apply₁₁]
    · simp [cycleModel,singleBlocks,cycleStep,Matrix.blockDiagonal_apply,
         Matrix.fromBlocks_apply₁₁,e,Ne.symm e]
  · simp [cycleModel,cycleStep,Matrix.fromBlocks_apply₁₂]
  · simp [cycleModel,cycleStep,Matrix.fromBlocks_apply₁₂]
  · simp [cycleModel,cycleStep,Matrix.fromBlocks_apply₂₁]
  · by_cases e : u=t
    · subst u
      simp [cycleModel,fiveBlocks,rotMatrix,cycleStep,Matrix.blockDiagonal_apply,
        Matrix.fromBlocks_apply₂₂,Matrix.fromBlocks_apply₁₁]
    · simp [cycleModel,fiveBlocks,rotMatrix,cycleStep,Matrix.blockDiagonal_apply,
         Matrix.fromBlocks_apply₂₂,Matrix.fromBlocks_apply₁₁,e,Ne.symm e]
  · simp [cycleModel,cycleStep,Matrix.fromBlocks_apply₂₂,Matrix.fromBlocks_apply₁₂]
  · simp [cycleModel,cycleStep,Matrix.fromBlocks_apply₂₁]
  · simp [cycleModel,cycleStep,Matrix.fromBlocks_apply₂₂,Matrix.fromBlocks_apply₂₁]
  · by_cases e : u=t
    · subst u
      simp [cycleModel,tenBlocks,rotMatrix,cycleStep,Matrix.blockDiagonal_apply,
        Matrix.fromBlocks_apply₂₂]
    · simp [cycleModel,tenBlocks,rotMatrix,cycleStep,Matrix.blockDiagonal_apply,
         Matrix.fromBlocks_apply₂₂,e,Ne.symm e]

private theorem raw_model :
    Matrix.reindex originalCycleAddress.symm originalCycleAddress.symm rawPull = cycleModel := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.reindex_apply,Equiv.symm_symm,cycle_model_entry]
  change (if originalCycleAddress j=literalStep (originalCycleAddress i) then (1:ℂ) else 0) =
    (if j=cycleStep i then 1 else 0)
  rw [original_cycle_step]
  by_cases e : j=cycleStep i
  · simp [e]
  · have ne : originalCycleAddress j ≠ originalCycleAddress (cycleStep i) :=
      fun q => e (originalCycleAddress.injective q)
    simp only [ite_eq_right ne,ite_eq_right e]

private theorem repeated_blocks {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (M : J → Matrix I I ℂ) :
    (Matrix.blockDiagonal M).charpoly=∏ j, (M j).charpoly := by
  have h : (Matrix.blockDiagonal M).charmatrix =
      Matrix.blockDiagonal (fun o => (M o).charmatrix) := by
    apply Matrix.ext
    rintro ⟨i,r⟩ ⟨j,q⟩
    by_cases e : r=q
    · subst q
      by_cases e' : i=j
      · subst j
        simp only [Matrix.charmatrix_apply_eq,Matrix.blockDiagonal_apply_eq]
      · have ne : (i,r)≠(j,r) := fun a => e' (congrArg Prod.fst a)
        simp only [Matrix.charmatrix_apply_ne _ _ _ ne,Matrix.blockDiagonal_apply_eq,
          Matrix.charmatrix_apply_ne _ _ _ e']
    · have ne : (i,r)≠(j,q) := fun a => e (congrArg Prod.snd a)
      simp only [Matrix.charmatrix_apply_ne _ _ _ ne,
        Matrix.blockDiagonal_apply_ne _ _ _ e,map_zero,neg_zero]
  change ((Matrix.blockDiagonal M).charmatrix).det=_
  rw [h,Matrix.det_blockDiagonal]; rfl

private theorem same_charpoly {I : Type} (A : Matrix I I ℂ)
    (a b : DecidableEq I) (c d : Fintype I) :
    @Matrix.charpoly ℂ _ I a c A = @Matrix.charpoly ℂ _ I b d A := by
  rw [Subsingleton.elim a b, Subsingleton.elim c d]

private theorem three_blocks {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (A : Matrix I I ℂ) (B : Matrix J J ℂ) (C : Matrix K K ℂ) :
    (Matrix.fromBlocks A 0 0 (Matrix.fromBlocks B 0 0 C)).charpoly =
      A.charpoly * (B.charpoly * C.charpoly) := by
  rw [Matrix.charpoly_fromBlocks_zero₁₂, Matrix.charpoly_fromBlocks_zero₁₂]

private theorem model_charpoly : cycleModel.charpoly=printedExceptionalPolynomial := by
  obtain ⟨n1,n5,n10⟩ := cycle_block_labels
  unfold cycleModel
  refine (same_charpoly _ _ _ _ _).trans ((three_blocks singleBlocks fiveBlocks tenBlocks).trans ?_)
  simp only [singleBlocks,fiveBlocks,tenBlocks,repeated_blocks]
  have r5 : (rotMatrix 5).charpoly=(X:Polynomial ℂ)^5-1 :=
    cycleRotation_charpoly 5 (by decide)
  have r10 : (rotMatrix 10).charpoly=(X:Polynomial ℂ)^10-1 :=
    cycleRotation_charpoly 10 (by decide)
  simp only [Matrix.charpoly_one,Fintype.card_fin,pow_one,r5,r10,Finset.prod_const,
    Finset.card_univ,n1,n5,n10,printedExceptionalPolynomial,mul_assoc]

private theorem mate_primary : (angular mate 1).charpoly=printedExceptionalPolynomial := by
  rw [← GapPair.Projected.positive_angle,← GapPair.Projected.mate_slots,
    GapPair.Projected.on_slots]
  refine primary_mate_raw.trans ?_
  exact ((Matrix.charpoly_reindex originalCycleAddress.symm rawPull).symm.trans
    (congrArg Matrix.charpoly raw_model)).trans model_charpoly

private def scaleSite (w : Fˣ) : Equiv.Perm Site where
  toFun i := (i.1,(w:F)*i.2)
  invFun i := (i.1,((w⁻¹ : Fˣ):F)*i.2)
  left_inv i := by
    refine Prod.ext rfl ?_
    change ((w⁻¹ : Fˣ):F)*((w:F)*i.2)=i.2
    rw [← mul_assoc,show ((w⁻¹ : Fˣ):F)*(w:F)=1 from
      congrArg (fun y : Fˣ => (y:F)) (inv_mul_cancel w),one_mul]
  right_inv i := by
    refine Prod.ext rfl ?_
    change (w:F)*(((w⁻¹ : Fˣ):F)*i.2)=i.2
    rw [← mul_assoc,show (w:F)*((w⁻¹ : Fˣ):F)=1 from
      congrArg (fun y : Fˣ => (y:F)) (mul_inv_cancel w),one_mul]

private theorem mate_scaled (w : Fˣ) (i j : Site) :
    mate (scaleSite w i) (scaleSite w j)=(w:F)*mate i j := by
  simp only [mate,chart,scaleSite,Equiv.coe_fn_mk,Pi.zero_apply,add_zero]
  ring

private theorem mate_at_clock (w : Fˣ) :
    (angular mate w).charpoly=(angular mate 1).charpoly := by
  symm
  apply GapPair.Projected.same_grid _ _ (Equiv.prodCongr (scaleSite w) (scaleSite w))
  intro i j
  change (25:ℂ)⁻¹ * phase ((w:F) *
    (mate i.1 j.2+mate j.1 i.2-mate i.1 i.2-mate j.1 j.2)) =
    (25:ℂ)⁻¹ * phase ((1:F) * (mate (scaleSite w i.1) (scaleSite w j.2)+
      mate (scaleSite w j.1) (scaleSite w i.2)-mate (scaleSite w i.1) (scaleSite w i.2)-
      mate (scaleSite w j.1) (scaleSite w j.2)))
  simp only [mate_scaled,one_mul]
  apply congrArg (fun z : F => (25:ℂ)⁻¹ * phase z)
  ring

theorem printed_exceptional_spectrum_native (w : Fˣ) :
    (angular witness w).charpoly=printedExceptionalPolynomial ∧
    (angular mate w).charpoly=printedExceptionalPolynomial := by
  have hmatch := GapPair.Projected.named_match w
  rw [GapPair.Projected.positive_angle,GapPair.Projected.positive_angle] at hmatch
  have m := (mate_at_clock w).trans mate_primary
  exact ⟨hmatch.trans m,m⟩

theorem printedExceptionalSpectrum : printedExceptionalSpectrumClaim :=
  printed_exceptional_spectrum_native

/-- The three characteristic polynomial evaluations include the centered gauge representative
(4,2,2). -/
theorem printedExceptionalSpectrumLiteral :
    (angular witness 1).charpoly=printedExceptionalPolynomial ∧
    (angular mate 1).charpoly=printedExceptionalPolynomial ∧
    (angular (shifted (4,2,2)) 1).charpoly=printedExceptionalPolynomial := by
  have w := (printedExceptionalSpectrum 1).1
  have m := (printed_exceptional_spectrum_native 1).2
  have s := GapPair.Projected.Strips.shifted_match (4,2,2) (1:Fˣ)
  rw [GapPair.Projected.positive_angle,GapPair.Projected.positive_angle] at s
  exact ⟨w,m,s.trans m⟩

/-- Splitting a ten-cycle into two five-cycles preserves total degree 625,
but flips the constant coefficient of the actual characteristic polynomial. -/
theorem split_ten_cycle_refuted :
    (angular mate 1).charpoly ≠
      (X-1)^25*((X:Polynomial ℂ)^5-1)^58*(X^10-1)^31 := by
  intro h
  have e := (printed_exceptional_spectrum_native 1).2
  have d := congrArg (fun p : Polynomial ℂ => p.eval 0) (e.symm.trans h)
  simp only [printedExceptionalPolynomial,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_one] at d
  norm_num at d

end LegendrePairs.Order25.FifthCensus.GapData
end
