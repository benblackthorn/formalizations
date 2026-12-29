module

public import Order25GapPairSamples
public import Order25GapPairReal
import Order25GapPairSelect

public section

/- Complexification of the original real equation space. The split
   uses both ordered residuals on the same square. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair

open scoped ComplexConjugate
open Sampling

variable {K : Type} [Field K]

theorem row_add (σ : K →+* ℂ) (H : Square) (X Y : Mat K) (i l : Axis) :
    rowValue σ H (X+Y) i l = rowValue σ H X i l + rowValue σ H Y i l := by
  unfold rowValue
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  change H i j * conj (H l j) * (σ (X i j + Y i j) - σ (X l j + Y l j)) = _
  rw [map_add,map_add]
  ring

theorem row_scale (σ : K →+* ℂ) (H : Square) (c : K) (X : Mat K) (i l : Axis) :
    rowValue σ H (c • X) i l = σ c * rowValue σ H X i l := by
  unfold rowValue
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change H i j * conj (H l j) * (σ (c * X i j) - σ (c * X l j)) = _
  rw [map_mul,map_mul]
  ring

/-- The K-linear space of solutions to the first-order row equations. -/
@[expose]
def tangent (σ : K →+* ℂ) (H : Square) : Submodule K (Mat K) where
  carrier := eqs σ H
  zero_mem' := by
    apply (rows_iff σ H _).mpr
    intro i l
    simp [rowValue]
  add_mem' := by
    intro X Y hx hy
    apply (rows_iff σ H _).mpr
    intro i l
    rw [row_add,(rows_iff σ H X).mp hx i l,(rows_iff σ H Y).mp hy i l,zero_add]
  smul_mem' := by
    intro c X hx
    apply (rows_iff σ H _).mpr
    intro i l
    rw [row_scale,(rows_iff σ H X).mp hx i l,mul_zero]

theorem full_read (σ : K →+* ℂ) (H : Square) :
    fullDim σ H = Module.finrank K ↥(tangent σ H) := by
  have e : Submodule.span K (eqs σ H) = tangent σ H := by
    change Submodule.span K (tangent σ H : Set (Mat K)) = tangent σ H
    rw [Submodule.span_eq]
  exact congrArg (fun P : Submodule K (Mat K) => Module.finrank K ↥P) e

theorem split_samples (H : Square) {J : Finset Cell}
    (h : Exact (tangent Complex.ofRealHom H) J) :
    Exact (tangent (RingHom.id ℂ) H) J := by
  constructor
  · intro X hx hz
    obtain ⟨hr,hi⟩ := (split_equations H X).mp hx
    have zr : realPart X = 0 := by
      apply h.zero _ hr
      intro p hp
      change (read X p).re = 0
      rw [hz p hp]; rfl
    have zi : imagPart X = 0 := by
      apply h.zero _ hi
      intro p hp
      change (read X p).im = 0
      rw [hz p hp]; rfl
    apply Matrix.ext
    intro i j
    apply Complex.ext
    · exact congrArg (fun Y : Mat ℝ => Y i j) zr
    · exact congrArg (fun Y : Mat ℝ => Y i j) zi
  · intro p hp
    obtain ⟨X,hx,hpX⟩ := h.fill p hp
    refine ⟨extend Complex.ofRealHom X,?_,transfer hpX⟩
    exact hx

theorem real_dimension (H : Square) :
    fullDim Complex.ofRealHom H = Module.finrank ℂ ↥(tangent (RingHom.id ℂ) H) := by
  obtain ⟨J,h⟩ := coordinates (tangent Complex.ofRealHom H)
  exact (full_read Complex.ofRealHom H).trans
    ((dimension h).trans (dimension (split_samples H h)).symm)

/-- The complex tangent space of the chosen example at its primary embedding. -/
abbrev single (b : Bool) := tangent (RingHom.id ℂ) (board b 1)

theorem single_iff (b : Bool) (X : V) :
    X ∈ single b ↔ packed b 1 (pack X) = pack X :=
  (split_equations _ X).trans (real_modes b X).symm

end LegendrePairs.Order25.FifthCensus.GapPair
end
