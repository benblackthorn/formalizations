module

public import Order25GapPairBerezinFixed
public import Order25GapPairPhysicalRankCast
public import Order25GapPairTangent
import Order25LinesEntries
import Mathlib.Algebra.Field.ZMod

/-! Before dephasing, identify the real tangent dimension with the primary fixed dimension and
the rational tangent dimension with the common fixed dimension for all four embeddings. -/

public section
noncomputable section

namespace LegendrePairs.Order25.FifthCensus.GapPair.BerezinNorm

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open Matrix
open scoped ComplexConjugate
open Sampling

/-- The complex fixed space of the angular Berezin matrix at exponent multiplier w. -/
@[expose] def fixedAt (A : GapData.EMatrix) (w : Fˣ) :
    Submodule ℂ (Slot → ℂ) :=
  ((GapData.angular A w).mulVecLin - LinearMap.id).ker

/-- The intersection of the four angular fixed spaces in the same coordinates. -/
@[expose] def fixedTogether (A : GapData.EMatrix) :
    Submodule ℂ (Slot → ℂ) :=
  ⨅ w : Fˣ, fixedAt A w

theorem fixedAt_iff (A : GapData.EMatrix) (h : GapData.isButson A)
    (w : Fˣ) (v : Slot → ℂ) :
    v ∈ fixedAt A w ↔ ∀ i l, GapData.residual (fun x y => (w : F) * A x y)
      (fun x y => v (x,y)) i l = 0 := by
  change v ∈ ((GapData.angular A w).mulVecLin - LinearMap.id).ker ↔ _
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
    sub_eq_zero, Matrix.mulVecLin_apply]
  exact angular_fixed_iff_ordered A h w v

private theorem together_read (A : GapData.EMatrix) (h : GapData.isButson A) :
    fixedTogether A = (physicalCoeffMatrix ℂ A).mulVecLin.ker := by
  ext v
  rw [fixedTogether, Submodule.mem_iInf, physicalCoeffMatrix_ker_iff]
  constructor
  · intro hv i l
    apply (physical_complex_rows A (fun x y => v (x,y)) i l).mp
    intro w hw
    exact (fixedAt_iff A h (Units.mk0 w hw) v).mp (hv (Units.mk0 w hw)) i l
  · intro hv w
    apply (fixedAt_iff A h w v).mpr
    intro i l
    exact (physical_complex_rows A (fun x y => v (x,y)) i l).mpr (hv i l)
      w.val w.ne_zero

private theorem tangent_read {K : Type} [Field K] [Algebra K ℂ]
    (A : GapData.EMatrix) (X : Mat K) :
    X ∈ tangent (algebraMap K ℂ) (GapData.entries A) ↔
      ∀ i l, GapData.residual A (fun x y => X x y) i l = 0 := by
  change X ∈ eqs (algebraMap K ℂ) (GapData.entries A) ↔ _
  rw [rows_iff]
  have same (i l : Axis) :
      rowValue (algebraMap K ℂ) (GapData.entries A) X i l =
        GapData.residual A (fun x y => X x y) i l := by
    unfold rowValue GapData.residual
    refine Finset.sum_congr rfl fun j _ => ?_
    change Lines.tone (A i j) * conj (Lines.tone (A l j)) *
      (algebraMap K ℂ (X i j) - algebraMap K ℂ (X l j)) =
      Lines.tone (A i j - A l j) * algebraMap K ℂ (X i j - X l j)
    rw [Lines.tone_sub, map_sub]
  simp only [same]

private theorem primary_read (A : GapData.EMatrix) (h : GapData.isButson A)
    (X : Mat ℂ) :
    X ∈ tangent (RingHom.id ℂ) (GapData.entries A) ↔
      (fun z : Slot => X z.1 z.2) ∈ fixedAt A 1 := by
  rw [fixedAt_iff A h]
  simpa only [Units.val_one, one_mul] using! (tangent_read A X)

private theorem rational_read (A : GapData.EMatrix) (X : Mat ℚ) :
    X ∈ tangent (Rat.castHom ℂ) (GapData.entries A) ↔
      (fun z : Slot => X z.1 z.2) ∈ (physicalCoeffMatrix ℚ A).mulVecLin.ker := by
  rw [physicalCoeffMatrix_ker_iff]
  change X ∈ tangent (algebraMap ℚ ℂ) (GapData.entries A) ↔ _
  rw [tangent_read]
  exact forall_congr' fun i => forall_congr' fun l => by
    simpa only [one_mul] using physical_rational_row A (fun x y => X x y) i l 1 one_ne_zero

private def curryingOn {K : Type} [Field K] (P : Submodule K (Mat K))
    (Q : Submodule K (Slot → K))
    (ok : ∀ X, X ∈ P ↔ (fun z : Slot => X z.1 z.2) ∈ Q) : ↥P ≃ₗ[K] ↥Q where
  toFun X := ⟨fun z => X.val z.1 z.2, (ok X.val).mp X.property⟩
  invFun v := ⟨Matrix.of (fun i j => v.val (i,j)), (ok _).mpr v.property⟩
  left_inv _ := Subtype.ext (Matrix.ext fun _ _ => rfl)
  right_inv _ := Subtype.ext (funext fun _ => rfl)
  map_add' _ _ := Subtype.ext (funext fun _ => rfl)
  map_smul' _ _ := Subtype.ext (funext fun _ => rfl)

/-- Normalize the ordered block Grams and identify the real and rational fixed dimensions
before dephasing. The real calculation uses one embedding and the rational calculation uses all
four. -/
theorem physical_fixed_space_interpretation (A : GapData.EMatrix)
    (h : GapData.isButson A) :
    (∀ w : Fˣ, let H := GapData.entries (fun i j => (w : F) * A i j)
      (leftMatrix H)ᴴ * leftMatrix H = (25 : ℂ) • (1 : Matrix Slot Slot ℂ) ∧
      (rightMatrix H)ᴴ * rightMatrix H = (25 : ℂ) • (1 : Matrix Slot Slot ℂ) ∧
      (25 : ℂ)⁻¹ • ((leftMatrix H)ᴴ * rightMatrix H) = GapData.angular A w) ∧
    fullDim Complex.ofRealHom (GapData.entries A) =
      Module.finrank ℂ ↥(fixedAt A 1) ∧
    fullDim (Rat.castHom ℂ) (GapData.entries A) =
      Module.finrank ℂ ↥(fixedTogether A) := by
  refine ⟨?_, ?_, ?_⟩
  · intro w
    have hb := physical_adjoint_mul _ (physical_clock_butson A h w.val w.ne_zero)
    exact ⟨hb.1, hb.2, scaled_cross_angular A w⟩
  · exact (real_dimension (GapData.entries A)).trans
      (curryingOn _ _ (primary_read A h)).finrank_eq
  · rw [full_read, together_read A h]
    exact (curryingOn _ _ (rational_read A)).finrank_eq.trans (physicalCoeffMatrix_nullity A)

end LegendrePairs.Order25.FifthCensus.GapPair.BerezinNorm
end
