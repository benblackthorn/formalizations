module

public import BHT11ShiftTowerDot
public import BHT11ShiftFlow
public import BHT11ClockDetect
public import BHP3OrderedCells
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Dimension.Finrank

import BHT11ShiftTowerRank
import BHT11ShiftSectorSum
import BHC5RowIncidence
import Mathlib.Data.Fintype.BigOperators

public section

noncomputable section
namespace Butson.ShiftChart.Tower

variable {ℓ : ℕ} [Fact ℓ.Prime]
open Butson.PrimeClock
open BHP3Rect Butson.SheetMeasure
open scoped ComplexConjugate

variable {ξ : ℂ} {K : Type} [Field K]

private theorem empty_key (a : WAt ℓ 0) : a = 0 := by
  funext i
  exact Fin.elim0 i

private theorem empty_sum (g : WAt ℓ 0 → ℂ) : (∑ a, g a) = g 0 := by
  rw [Finset.sum_eq_single (0 : WAt ℓ 0)]
  · intro a _ e
    exact False.elim (e (empty_key a))
  · exact fun h => False.elim (h (Finset.mem_univ _))

omit [Fact ℓ.Prime] in
private theorem empty_slot (H : Matrix (AxisAt ℓ) (AxisAt ℓ) ℂ) (ξ : ℂ) (i j : SiteAt ℓ 0) :
    paired (p := ℓ) (r := 0) H ξ i j = H i.1 j.1 := by
  change H i.1 j.1 * wave ξ i.2 j.2 = _
  simp [wave]

/-- Extend a seed array to the product by ignoring both added word coordinates. -/
def enlarge (X : Matrix (AxisAt ℓ) (AxisAt ℓ) K) : Matrix (SiteAt ℓ 0) (SiteAt ℓ 0) K :=
  Matrix.of fun i j => X i.1 j.1

/-- Restrict a product array to the two all-zero words. -/
def trim (Y : Matrix (SiteAt ℓ 0) (SiteAt ℓ 0) K) : Matrix (AxisAt ℓ) (AxisAt ℓ) K :=
  Matrix.of fun i j => Y (i,0) (j,0)

omit [Field K] in
theorem enlarge_trim (Y : Matrix (SiteAt ℓ 0) (SiteAt ℓ 0) K) : enlarge (trim Y) = Y := by
  apply Matrix.ext
  intro i j
  obtain ⟨i,U⟩ := i
  obtain ⟨j,B⟩ := j
  change Y (i,0) (j,0) = Y (i,U) (j,B)
  rw [empty_key U, empty_key B]

theorem enlarge_rows (σ : K →+* ℂ) (H : Matrix (AxisAt ℓ) (AxisAt ℓ) ℂ) (ξ : ℂ)
    (X : Matrix (AxisAt ℓ) (AxisAt ℓ) K) :
    enlarge X ∈ Numbered.rows σ (paired (p := ℓ) (r := 0) H ξ) ↔
      X ∈ Numbered.rows σ H := by
  rw [Cyclo.all_rows, Cyclo.all_rows]
  have each (i m : SiteAt ℓ 0) :
      (∑ j : SiteAt ℓ 0, paired (p := ℓ) (r := 0) H ξ i j *
        conj (paired (p := ℓ) (r := 0) H ξ m j) *
        (σ (enlarge X i j) - σ (enlarge X m j))) =
      ∑ j : AxisAt ℓ, H i.1 j * conj (H m.1 j) * (σ (X i.1 j) - σ (X m.1 j)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [empty_sum, empty_slot, empty_slot]; rfl
  constructor
  · intro h i m
    exact (each (i,0) (m,0)).symm.trans (h (i,0) (m,0))
  · intro h i m
    exact (each i m).trans (h i.1 m.1)

/-- This is a reindexing of the original row equations, not a new tensor hypothesis. -/
def emptyEquiv (σ : K →+* ℂ) (H : Matrix (AxisAt ℓ) (AxisAt ℓ) ℂ) (ξ : ℂ) :
    Numbered.rows σ H ≃ₗ[K] Numbered.rows σ (paired (p := ℓ) (r := 0) H ξ) where
  toFun X := ⟨enlarge X.val, (enlarge_rows σ H ξ X.val).mpr X.property⟩
  invFun Y := ⟨trim Y.val, (enlarge_rows σ H ξ (trim Y.val)).mp (by
    rw [enlarge_trim]
    exact Y.property)⟩
  left_inv := by
    intro X
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    rfl
  right_inv := by
    intro Y
    apply Subtype.ext
    exact enlarge_trim Y.val
  map_add' := by
    intro X Y
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    rfl
  map_smul' := by
    intro c X
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    rfl

theorem real_seed (hz : IsPrimitiveRoot ξ ℓ) (π : ZMod ℓ → Equiv.Perm (ZMod ℓ))
    (D : ZMod ℓ → (ZMod ℓ) → (ZMod ℓ)) :
    (∑ h : ZMod ℓ, Module.finrank ℂ (sector ξ π D ({1} : Set (ZMod ℓ)ˣ) h 0)) =
      Module.finrank ℝ (Numbered.rows Complex.ofRealHom (seed ξ π D)) := by
  rw [LinearEquiv.finrank_eq (emptyEquiv Complex.ofRealHom (seed ξ π D) ξ),
    real_total hz π D 0, total_zero]

theorem rational_seed (hz : IsPrimitiveRoot ξ ℓ) (π : ZMod ℓ → Equiv.Perm (ZMod ℓ))
    (D : ZMod ℓ → (ZMod ℓ) → (ZMod ℓ)) :
    (∑ h : ZMod ℓ, Module.finrank ℂ (sector ξ π D (Set.univ : Set (ZMod ℓ)ˣ) h 0)) =
      Module.finrank ℚ (Numbered.rows (Rat.castHom ℂ) (seed ξ π D)) := by
  rw [LinearEquiv.finrank_eq (emptyEquiv (Rat.castHom ℂ) (seed ξ π D) ξ),
    rational_total hz π D 0, total_zero]

end Butson.ShiftChart.Tower
end
