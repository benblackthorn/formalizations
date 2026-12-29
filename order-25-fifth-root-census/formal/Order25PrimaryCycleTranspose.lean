module

public import Order25GapPairLiteralStatement
import Order25GapPairBerezinFixed
import Order25GapPairOriginalDomain

/-! Relate the weighted actions on velocity entries before and after transposition. -/

public section
noncomputable section



namespace LegendrePairs.Order25.FifthCensus.GapData.PrimaryProduct

open Matrix
open GapPair.BerezinNorm (angular_fixed_iff_ordered)

variable {K : Type} [Field K] [Algebra K ℂ]

private theorem cast_residual (A : EMatrix) (V : Motion K) (i r : Axis) :
    residual A (fun x y => algebraMap K ℂ (V x y)) i r = residual A V i r := by
  unfold residual
  refine Finset.sum_congr rfl fun j _ => ?_
  change phase (A i j - A r j) * (algebraMap K ℂ (V i j) - algebraMap K ℂ (V r j)) =
    phase (A i j - A r j) * algebraMap K ℂ (V i j - V r j)
  rw [map_sub]

private theorem row_action (A : EMatrix) (h : isButson A) (V : Motion K) :
    angular A 1 *ᵥ (fun z => algebraMap K ℂ (V z.1 z.2)) =
      (fun z => algebraMap K ℂ (V z.1 z.2)) ↔ ∀ i r, residual A V i r = 0 := by
  rw [angular_fixed_iff_ordered A h]
  simp only [Units.val_one,one_mul,cast_residual]

private theorem transpose_action (A : EMatrix) (v : Grid → ℂ) :
    angular (transposed A) 1 *ᵥ (fun z => v z.swap) =
      (fun z => (angular A 1 *ᵥ v) z.swap) := by
  funext i
  let e : Grid ≃ Grid := Equiv.prodComm Axis Axis
  let f := fun j => angular A 1 i.swap j * v j
  change (∑ j, angular (transposed A) 1 i j * v j.swap) = ∑ j, f j
  rw [← Equiv.sum_comp e f]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (25:ℂ)⁻¹ * phase (1 * (A j.2 i.1 + A i.2 j.1 - A i.2 i.1 - A j.2 j.1)) *
      v j.swap =
    (25:ℂ)⁻¹ * phase (1 * (A i.2 j.1 + A j.2 i.1 - A i.2 i.1 - A j.2 j.1)) *
      v j.swap
  rw [add_comm (A j.2 i.1) (A i.2 j.1)]

/-- On the same velocity entries, the ordered row equations are exactly
the ordered column equations. In particular this works over ℝ and ℚ,
without inferring simultaneous fixed spaces from individual spectra. -/
theorem ordered_rows_columns (A : EMatrix) (h : isButson A) (V : Motion K) :
    (∀ i r, residual A V i r = 0) ↔
      (∀ i r, residual (transposed A) (fun x y => V y x) i r = 0) := by
  have ht : isButson (transposed A) := GapPair.Projected.transpose_B (A := A) h
  rw [← row_action A h V,← row_action (transposed A) ht (fun x y => V y x)]
  let v : Grid → ℂ := fun z => algebraMap K ℂ (V z.1 z.2)
  change angular A 1 *ᵥ v = v ↔
    angular (transposed A) 1 *ᵥ (fun z => v z.swap) = (fun z => v z.swap)
  rw [transpose_action]
  constructor
  · intro e
    rw [e]
  · intro e
    exact funext fun z => congrFun e z.swap

end LegendrePairs.Order25.FifthCensus.GapData.PrimaryProduct
end
