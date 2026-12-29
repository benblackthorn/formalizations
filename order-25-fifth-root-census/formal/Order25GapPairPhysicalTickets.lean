module

public import Order25GapPairRational
public import Order25GapPairLiteralStatement
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Compare the rational equations with the four systems obtained at the nontrivial complex
characters. -/

public section

namespace LegendrePairs.Order25.FifthCensus.GapPair

open LegendrePairs.Order25.Lines (tone)

variable {K L : Type} [Field K] [Field L]

/-- The actual ordered (i,l) residual, grouped by its original fifth-root
exponent difference, without selecting a chart or a distinguished board. -/
@[expose] def physicalBucket (A : GapData.EMatrix)
    (V : GapData.Motion K) (i l : Axis) (t : F) : K :=
  ∑ j : Axis, if A i j - A l j = t then V i j - V l j else 0

theorem physical_residual_read [Algebra K ℂ] (A : GapData.EMatrix)
    (V : GapData.Motion K) (i l : Axis) (u : F) :
    GapData.residual (fun x y => u * A x y) V i l =
      sumAt (algebraMap K ℂ) (physicalBucket A V i l) u := by
  unfold GapData.residual sumAt physicalBucket
  simp only [map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (A i j - A l j)]
  · rw [ite_eq_left rfl, ← mul_sub]
  · intro t _ ne
    rw [ite_eq_right (Ne.symm ne), map_zero, mul_zero]
  · simp

theorem physical_bucket_map (σ : K →+* L) (A : GapData.EMatrix)
    (V : GapData.Motion K) (i l : Axis) (t : F) :
    physicalBucket A (fun x y => σ (V x y)) i l t =
      σ (physicalBucket A V i l t) := by
  unfold physicalBucket
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : A i j - A l j = t
  · simp only [ite_eq_left h, map_sub]
  · simp only [ite_eq_right h, map_zero]

/-- In particular, taking σ = Rat.castHom ℂ keeps the same four integer
coefficient rows: each coordinate subtracts bucket 4 before or after casting. -/
theorem physical_four_map (σ : K →+* L) (A : GapData.EMatrix)
    (V : GapData.Motion K) (i l : Axis) :
    four (physicalBucket A (fun x y => σ (V x y)) i l) =
      (σ (four (physicalBucket A V i l)).1,
       σ (four (physicalBucket A V i l)).2.1,
       σ (four (physicalBucket A V i l)).2.2.1,
       σ (four (physicalBucket A V i l)).2.2.2) := by
  simp only [four, physical_bucket_map, map_sub]

theorem physical_rational_row (A : GapData.EMatrix)
    (V : GapData.Motion ℚ) (i l : Axis) (u : F) (hu : u ≠ 0) :
    GapData.residual (fun x y => u * A x y) V i l = 0 ↔
      four (physicalBucket A V i l) = (0,0,0,0) := by
  rw [physical_residual_read]
  change sumAt (Rat.castHom ℂ) (physicalBucket A V i l) u = 0 ↔ _
  rw [four_read (Rat.castHom ℂ) _ u hu]
  exact rational_four u hu _

theorem physical_complex_rows (A : GapData.EMatrix)
    (V : GapData.Motion ℂ) (i l : Axis) :
    (∀ u : F, u ≠ 0 →
      GapData.residual (fun x y => u * A x y) V i l = 0) ↔
      four (physicalBucket A V i l) = (0,0,0,0) := by
  simp only [physical_residual_read]
  exact all_freq_iff (algebraMap ℂ ℂ) (physicalBucket A V i l)

end LegendrePairs.Order25.FifthCensus.GapPair
