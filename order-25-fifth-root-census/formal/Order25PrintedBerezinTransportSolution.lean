module

public import Order25PrintedBerezinTransportStatement
public import Order25GapPairBerezinInterpretation
import Order25GapPairRanks
import Order25GapPairPhysical
import Order25LinesEntries

/-! Verify the passage between ordered Berezin fixed spaces and the two defects. -/

public section
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapData

open scoped BigOperators Classical ComplexConjugate
open Matrix
open GapPair (board digit port tilt offset eqs fullDim exact_ranks input)
open GapPair.BerezinNorm
  (leftMatrix rightMatrix fixedAt fixedTogether physical_fixed_space_interpretation
    angular_fixed_iff_ordered)

private theorem ordered_left_read (H : Square) :
    orderedBerezinBlock H Prod.fst = leftMatrix H := by
  ext ⟨i,l⟩ ⟨x,y⟩; rfl

private theorem ordered_right_read (H : Square) :
    orderedBerezinBlock H Prod.snd = rightMatrix H := by
  ext ⟨i,l⟩ ⟨x,y⟩; rfl

private theorem ordered_dimension_read (K : Type) [Field K] [Algebra K ℂ]
    (A : EMatrix) :
    orderedBerezinDimension K A = fullDim (algebraMap K ℂ) (entries A) := by
  have e : {V : Matrix Site Site K |
      ∀ i l, residual A (fun x y => V x y) i l = 0} =
      eqs (algebraMap K ℂ) (entries A) := by
    ext V
    change (∀ i l, residual A (fun x y => V x y) i l = 0) ↔
      ∀ i l, i ≠ l → (∑ j : Site, entries A i j * conj (entries A l j) *
        (algebraMap K ℂ (V i j) - algebraMap K ℂ (V l j))) = 0
    have row_read (i l : Site) :
        (∑ j : Site, entries A i j * conj (entries A l j) *
          (algebraMap K ℂ (V i j) - algebraMap K ℂ (V l j))) =
        residual A (fun x y => V x y) i l := by
      unfold residual
      refine Finset.sum_congr rfl fun j _ => ?_
      change Lines.tone (A i j) * conj (Lines.tone (A l j)) *
        (algebraMap K ℂ (V i j) - algebraMap K ℂ (V l j)) =
        Lines.tone (A i j - A l j) * algebraMap K ℂ (V i j - V l j)
      rw [Lines.tone_sub,map_sub]
    constructor
    · intro h i l _
      exact (row_read i l).trans (h i l)
    · intro h i l
      by_cases h' : i = l
      · subst l
        simp [residual]
      · exact (row_read i l).symm.trans (h i l h')
  unfold orderedBerezinDimension fullDim
  rw [e]

/-- The inverse and the unitary law follow on the actual square ordered
maps. This normalization is independent of any Fourier chart. -/
private theorem ordered_inverse_unitary (X Y U : Matrix Grid Grid ℂ)
    (hX : Xᴴ * X = (25 : ℂ) • (1 : Matrix Grid Grid ℂ))
    (hY : Yᴴ * Y = (25 : ℂ) • (1 : Matrix Grid Grid ℂ))
    (hCross : (25 : ℂ)⁻¹ • (Xᴴ * Y) = U) :
    U = X⁻¹ * Y ∧ Uᴴ * U = 1 := by
  let S : Matrix Grid Grid ℂ := (25 : ℂ)⁻¹ • Xᴴ
  have hSX : S * X = 1 := by
    change ((25 : ℂ)⁻¹ • Xᴴ) * X = _
    rw [Matrix.smul_mul,hX,smul_smul]; norm_num
  have hXS : X * S = 1 := mul_eq_one_comm.mp hSX
  have hInv : X⁻¹ = S := Matrix.inv_eq_left_inv hSX
  have hU : U = S * Y := by
    change U = ((25 : ℂ)⁻¹ • Xᴴ) * Y
    rw [Matrix.smul_mul]
    exact hCross.symm
  have hXY : X * U = Y := by rw [hU,← mul_assoc,hXS,one_mul]
  refine ⟨hU.trans (congrArg (fun V : Matrix Grid Grid ℂ => V * Y) hInv.symm),?_⟩
  have he : (25 : ℂ) • (Uᴴ * U) = (25 : ℂ) • (1 : Matrix Grid Grid ℂ) := by
    calc
      _ = Uᴴ * (Xᴴ * X) * U := by
        rw [hX,Matrix.mul_smul,mul_one,Matrix.smul_mul]
      _ = (X * U)ᴴ * (X * U) := by rw [Matrix.conjTranspose_mul]; simp only [mul_assoc]
      _ = _ := by rw [hXY]; exact hY
  have h25 : (25 : ℂ) ≠ 0 := by norm_num
  simpa only [smul_smul,inv_mul_cancel₀ h25,one_smul] using
    congrArg (fun M : Matrix Grid Grid ℂ => (25 : ℂ)⁻¹ • M) he

/-- Exact original ordered blocks, fixed spaces and pre-dephasing dimensions. -/
theorem printed_berezin_transport_native (A : EMatrix) (hA : isButson A) :
    (∀ w : Fˣ,
      let H := entries (fun i j => (w : F) * A i j)
      let X := orderedBerezinBlock H Prod.fst
      let Y := orderedBerezinBlock H Prod.snd
      Xᴴ * X = (25 : ℂ) • (1 : Matrix Grid Grid ℂ) ∧
      Yᴴ * Y = (25 : ℂ) • (1 : Matrix Grid Grid ℂ) ∧
      (25 : ℂ)⁻¹ • (Xᴴ * Y) = angular A w ∧
      angular A w = X⁻¹ * Y ∧
      (angular A w)ᴴ * angular A w = 1 ∧
      ∀ v : Grid → ℂ, (angular A w *ᵥ v = v ↔
        ∀ i l, residual (fun x y => (w : F) * A x y) (fun x y => v (x,y)) i l = 0)) ∧
    orderedBerezinDimension ℝ A = Module.finrank ℂ ↥(fixedAt A 1) ∧
    orderedBerezinDimension ℚ A = Module.finrank ℂ ↥(fixedTogether A) := by
  obtain ⟨hBlocks,hReal,hRat⟩ := physical_fixed_space_interpretation A hA
  refine ⟨?_,(ordered_dimension_read ℝ A).trans hReal,(ordered_dimension_read ℚ A).trans hRat⟩
  intro w
  dsimp only
  rw [ordered_left_read,ordered_right_read]
  obtain ⟨hX,hY,hC⟩ := hBlocks w
  have hu := ordered_inverse_unitary _ _ _ hX hY hC
  exact ⟨hX,hY,hC,hu.1,hu.2,angular_fixed_iff_ordered A hA w⟩

theorem printedBerezinTransport : printedBerezinTransportClaim := by
  intro A hA
  have h := printed_berezin_transport_native A hA
  exact ⟨h.1,h.2.1,h.2.2⟩

private theorem mate_board_read : entries mate = board false 1 := by
  funext i j
  change phase (i.2*j.1 + specialLabel i.1 j.1*j.2 + 0) =
    phase (1*(i.2*j.1 + j.2*port j.1 i.1 + 0*offset i.1 j.1))
  apply congrArg phase
  simp only [zero_mul,add_zero,one_mul,show port j.1 i.1 = specialLabel i.1 j.1 from rfl]
  exact congrArg (fun x : F => i.2*j.1+x) (mul_comm _ _)

private theorem mate_butson : isButson mate := by
  change butson (entries mate)
  rw [mate_board_read]
  exact ((input false) 1 (by decide)).1.1

private theorem mate_ordered_sizes :
    orderedBerezinDimension ℝ mate = 113 ∧ orderedBerezinDimension ℚ mate = 89 := by
  have h := exact_ranks false (0,0) (0,0)
  rw [ordered_dimension_read,ordered_dimension_read,mate_board_read]
  exact ⟨h.1,h.2.1⟩

/-- The literal original zero-offset mate meets the sole Butson hypothesis.
Its primary and simultaneous fixed spaces have different dimensions. -/
theorem printedBerezinTransport_mate :
    isButson mate ∧
    Module.finrank ℂ ↥(fixedAt mate 1) = 113 ∧
    Module.finrank ℂ ↥(fixedTogether mate) = 89 := by
  have hp := (printedBerezinTransport mate mate_butson).2.1
  have hn := (printed_berezin_transport_native mate mate_butson).2.2
  exact ⟨mate_butson,hp.symm.trans mate_ordered_sizes.1,
    hn.symm.trans mate_ordered_sizes.2⟩

/-- Holding only the primary clock fixed misreads the original rational space. -/
theorem single_clock_rational_mate_refuted :
    ¬ (orderedBerezinDimension ℚ mate = Module.finrank ℂ ↥(fixedAt mate 1)) := by
  intro bad
  have e : (89 : ℕ) = 113 :=
    mate_ordered_sizes.2.symm.trans (bad.trans printedBerezinTransport_mate.2.1)
  exact (by decide : (89 : ℕ) ≠ 113) e

end LegendrePairs.Order25.FifthCensus.GapData
end
