module

public import Order25GapPairBerezinNorm
public import Order25GapPairPhysicalClockGram
import Order25LinesEntries
import Mathlib.Data.Fintype.BigOperators

/-! Identify angular fixed vectors with solutions of the ordered first-order equations. -/

public section
noncomputable section

namespace LegendrePairs.Order25.FifthCensus.GapPair.BerezinNorm

open Matrix
open scoped ComplexConjugate

private theorem left_read (H : Square) (v : Slot → ℂ) (i j : Axis) :
    (leftMatrix H *ᵥ v) (i,j) = ∑ y, H i y * conj (H j y) * v (i,y) := by
  classical
  change (∑ z : Slot, (if i = z.1 then H i z.2 * conj (H j z.2) else 0) * v z) = _
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp
  · intro x _ hx
    simp [Ne.symm hx]
  · simp

private theorem right_read (H : Square) (v : Slot → ℂ) (i j : Axis) :
    (rightMatrix H *ᵥ v) (i,j) = ∑ y, H i y * conj (H j y) * v (j,y) := by
  classical
  change (∑ z : Slot, (if j = z.1 then H i z.2 * conj (H j z.2) else 0) * v z) = _
  rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
  · simp
  · intro x _ hx
    simp [Ne.symm hx]
  · simp

private theorem ordered_difference (A : GapData.EMatrix) (v : Slot → ℂ)
    (i l : Axis) :
    (leftMatrix (GapData.entries A) *ᵥ v) (i,l) -
        (rightMatrix (GapData.entries A) *ᵥ v) (i,l) =
      GapData.residual A (fun x y => v (x,y)) i l := by
  rw [left_read, right_read, ← Finset.sum_sub_distrib]
  unfold GapData.residual
  refine Finset.sum_congr rfl fun j _ => ?_
  change Lines.tone (A i j) * conj (Lines.tone (A l j)) * v (i,j) -
    Lines.tone (A i j) * conj (Lines.tone (A l j)) * v (l,j) =
      Lines.tone (A i j - A l j) * (v (i,j) - v (l,j))
  rw [Lines.tone_sub, mul_sub]

theorem physical_adjoint_mul (A : GapData.EMatrix) (h : GapData.isButson A) :
    (leftMatrix (GapData.entries A))ᴴ * leftMatrix (GapData.entries A) =
      (25 : ℂ) • (1 : Matrix Slot Slot ℂ) ∧
    (rightMatrix (GapData.entries A))ᴴ * rightMatrix (GapData.entries A) =
      (25 : ℂ) • (1 : Matrix Slot Slot ℂ) :=
  ⟨left_adjoint_mul _ h.2 (fun i y => Lines.tone_unit (A i y)),
   right_adjoint_mul _ h.2 (fun i y => Lines.tone_unit (A i y))⟩

theorem scaled_cross_angular (A : GapData.EMatrix) (w : Fˣ) :
    let H := GapData.entries (fun i j => (w : F) * A i j)
    (25 : ℂ)⁻¹ • ((leftMatrix H)ᴴ * rightMatrix H) =
      GapData.angular A w := by
  ext ⟨i,y⟩ ⟨j,t⟩
  rw [Matrix.smul_apply, cross_entry]
  let u := (w : F)
  change (25 : ℂ)⁻¹ * (conj (Lines.tone (u * A i y)) *
    Lines.tone (u * A j y) * Lines.tone (u * A i t) *
    conj (Lines.tone (u * A j t))) =
      (25 : ℂ)⁻¹ * Lines.tone (u * (A i t + A j y - A i y - A j t))
  congr 1
  calc
    _ = (Lines.tone (u * A i t) * conj (Lines.tone (u * A i y))) *
        (Lines.tone (u * A j y) * conj (Lines.tone (u * A j t))) := by ring
    _ = _ := by
      rw [← Lines.tone_sub, ← Lines.tone_sub, ← Lines.tone_add]
      exact congrArg Lines.tone (by ring)

theorem angular_fixed_iff_ordered (A : GapData.EMatrix)
    (h : GapData.isButson A) (w : Fˣ) (v : Slot → ℂ) :
    GapData.angular A w *ᵥ v = v ↔
      ∀ i l, GapData.residual (fun x y => (w : F) * A x y)
        (fun x y => v (x,y)) i l = 0 := by
  let : Nontrivial F := ⟨1,0,by decide⟩
  let D : GapData.EMatrix := fun x y => (w : F) * A x y
  let H := GapData.entries D
  let X := leftMatrix H
  let Y := rightMatrix H
  let S : Matrix Slot Slot ℂ := (25 : ℂ)⁻¹ • Xᴴ
  have hD : GapData.isButson D :=
    physical_clock_butson A h w.val w.ne_zero
  have hSX : S * X = 1 := by
    change ((25 : ℂ)⁻¹ • Xᴴ) * X = 1
    rw [Matrix.smul_mul]
    change (25 : ℂ)⁻¹ • ((leftMatrix (GapData.entries D))ᴴ *
      leftMatrix (GapData.entries D)) = 1
    rw [(physical_adjoint_mul D hD).1, smul_smul]
    norm_num
  have hXS : X * S = 1 := mul_eq_one_comm.mp hSX
  have hAng : GapData.angular A w = S * Y := by
    change GapData.angular A w = ((25 : ℂ)⁻¹ • Xᴴ) * Y
    rw [Matrix.smul_mul]
    exact (scaled_cross_angular A w).symm
  have eq_iff : Y *ᵥ v = X *ᵥ v ↔
      ∀ i l, GapData.residual D (fun x y => v (x,y)) i l = 0 := by
    constructor
    · intro e i l
      rw [← ordered_difference D, show leftMatrix (GapData.entries D) = X from rfl,
        show rightMatrix (GapData.entries D) = Y from rfl, e, sub_self]
    · intro e
      funext z
      rcases z with ⟨i,l⟩
      exact (sub_eq_zero.mp ((ordered_difference D v i l).trans (e i l))).symm
  rw [hAng, ← eq_iff, ← Matrix.mulVec_mulVec]
  constructor
  · intro e
    have hit := congrArg (fun f => X *ᵥ f) e
    rwa [Matrix.mulVec_mulVec, hXS, Matrix.one_mulVec] at hit
  · intro e
    rw [e, Matrix.mulVec_mulVec, hSX, Matrix.one_mulVec]

end LegendrePairs.Order25.FifthCensus.GapPair.BerezinNorm
end
