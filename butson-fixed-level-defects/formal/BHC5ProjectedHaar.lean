module

public import BHC5HaarPieces
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions

import BHC5HaarSections

public section

/-! Compare two actual normalized group measures on the common ambient
carrier. The incidence x₁ y ∈ Z is measured on L × H, not by making
the first and second coordinates of L independent. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace Butson.SheetMeasure.Physical

variable {D P : Type*} [Group D] [Group P] [MeasurableSpace D] [MeasurableSpace P]
    [MeasurableMul₂ D] {L : Subgroup (D × P)} {H : Subgroup D}
    [MeasurableMul₂ L] [MeasurableMul L] [MeasurableInv L] [MeasurableMul H]
    (μ : Measure L) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ]
    (ν : Measure H) [IsProbabilityMeasure ν] [Measure.IsMulLeftInvariant ν]

theorem projected (image : L.map (MonoidHom.fst D P) = H) :
    Measure.map (project L) μ = Measure.map (fun h : H => (h : D)) ν := by
  have mp : Measurable (project L) := measurable_fst.comp measurable_subtypeVal
  have mi : Measurable (fun h : H => (h : D)) := measurable_subtypeVal
  apply Measure.ext
  intro Z mz
  rw [Measure.map_apply mp mz, Measure.map_apply mi mz]
  let S := (fun v : L × H => project L v.1 * (v.2 : D)) ⁻¹' Z
  have ms : MeasurableSet S := ((mp.comp measurable_fst).mul (mi.comp measurable_snd)) mz
  have left : ∀ x : L, ν (Prod.mk x ⁻¹' S) = ν ((fun h : H => (h : D)) ⁻¹' Z) := by
    intro x
    have hx : x.1.1 ∈ H := by
      rw [← image]
      exact Subgroup.mem_map.mpr ⟨x.1, x.2, rfl⟩
    exact measure_preimage_mul ν (⟨x.1.1, hx⟩ : H) ((fun h : H => (h : D)) ⁻¹' Z)
  have right : ∀ y : H, μ ((fun x => (x, y)) ⁻¹' S) = μ (project L ⁻¹' Z) := by
    intro y
    have hy : y.1 ∈ L.map (MonoidHom.fst D P) := by rw [image]; exact y.2
    obtain ⟨v, hv, eq⟩ := Subgroup.mem_map.mp hy
    have fst : v.1 = y.1 := eq
    let u : L := ⟨v, hv⟩
    have same : (fun x => (x, y)) ⁻¹' S = (fun x => x * u) ⁻¹' (project L ⁻¹' Z) := by
      ext x
      change x.1.1 * y.1 ∈ Z ↔ x.1.1 * v.1 ∈ Z
      rw [fst]
    rw [same]
    exact LocalVolume.pull_right μ (mp mz) u
  have h := LocalVolume.sections μ ν ms _ left
  rw [lintegral_congr (g := fun _ : H => μ (project L ⁻¹' Z)) right,
    lintegral_const] at h
  simpa only [measure_univ, mul_one] using h

variable [TopologicalSpace D] [TopologicalSpace P] [T1Space P]
  [OpensMeasurableSpace D] [OpensMeasurableSpace P]

/-- Feed the actual projection and finite slicing into the local-weight
receiver. Instantiate image by cyclic_first or joint_first separately. -/
theorem physical_sheets (image : L.map (MonoidHom.fst D P) = H)
    (closed : IsClosed (L : Set (D × P))) :
    Sheets L μ (Measure.map (fun h : H => (h : D)) ν) := by
  refine ⟨measurable_fst.comp measurable_subtypeVal, projected μ ν image, ?_, ?_⟩
  · intro t
    have mt : Measurable (fun x : L => x.1.2) := measurable_snd.comp measurable_subtypeVal
    exact mt (show IsClosed ({t} : Set P) from isClosed_singleton).measurableSet
  · have f : Continuous (fun d : D => (d, (1 : P))) :=
      continuous_id'.prodMk continuous_const
    exact (closed.preimage f).measurableSet

end Butson.SheetMeasure.Physical
end
