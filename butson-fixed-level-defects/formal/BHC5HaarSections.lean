module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

public section

/-! A left-invariant probability suffices. Tonelli on the incidence
x⁻¹ y ∈ A proves inversion invariance, then right translation on every
measurable section. No unimodularity or connectedness premise. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace Butson.SheetMeasure.LocalVolume

variable {V G : Type*} [MeasurableSpace V] [MeasurableSpace G]

theorem sections (m : Measure V) (ν : Measure G) [SFinite m] [SFinite ν]
    {S : Set (V × G)} (hs : MeasurableSet S) (b : ℝ≥0∞)
    (constant : ∀ x : V, ν (Prod.mk x ⁻¹' S) = b) :
    (∫⁻ g, m ((fun x => (x, g)) ⁻¹' S) ∂ν) = b * m univ := by
  rw [← Measure.prod_apply_symm hs, Measure.prod_apply hs]
  exact (lintegral_congr (g := fun _ : V => b) constant).trans (lintegral_const b)

variable [Group G] [MeasurableMul₂ G] [MeasurableMul G] [MeasurableInv G]
  (ν : Measure G) [IsProbabilityMeasure ν] [Measure.IsMulLeftInvariant ν]

omit [MeasurableMul₂ G] [MeasurableInv G] [IsProbabilityMeasure ν] in
private theorem inverse_section (A : Set G) (y : G) :
    ν ((fun g => g⁻¹ * y) ⁻¹' A) = ν (Inv.inv ⁻¹' A) := by
  have eq : (fun g => g⁻¹ * y) ⁻¹' A = (fun g => y⁻¹ * g) ⁻¹' (Inv.inv ⁻¹' A) := by
    ext g
    simp only [mem_preimage, mul_inv_rev, inv_inv]
  rw [eq, measure_preimage_mul]

theorem normalized_inverse {A : Set G} (ha : MeasurableSet A) :
    ν (Inv.inv ⁻¹' A) = ν A := by
  let S := (fun p : G × G => p.1⁻¹ * p.2) ⁻¹' A
  have mp : Measurable (fun p : G × G => p.1⁻¹ * p.2) := measurable_fst.inv.mul measurable_snd
  have hs : MeasurableSet S := mp ha
  have left : ∀ x : G, ν (Prod.mk x ⁻¹' S) = ν A :=
    fun x => measure_preimage_mul ν x⁻¹ A
  have right : ∀ y : G, ν ((fun x => (x, y)) ⁻¹' S) = ν (Inv.inv ⁻¹' A) :=
    fun y => inverse_section ν A y
  have h := sections ν ν hs (ν A) left
  rw [lintegral_congr (g := fun _ : G => ν (Inv.inv ⁻¹' A)) right, lintegral_const,
    measure_univ] at h
  simpa only [mul_one] using h

theorem pull_inverse {A : Set G} (ha : MeasurableSet A) (y : G) :
    ν ((fun g => g⁻¹ * y) ⁻¹' A) = ν A :=
  (inverse_section ν A y).trans (normalized_inverse ν ha)

theorem pull_right {A : Set G} (ha : MeasurableSet A) (x : G) :
    ν ((fun g => g * x) ⁻¹' A) = ν A := by
  have mr : Measurable (fun g : G => g * x) := measurable_id.mul measurable_const
  exact (normalized_inverse ν (mr ha)).symm.trans (pull_inverse ν ha x)

/-- E_g and F_g are BOTH restricted. There is no translation of a
point outside its coordinate patch. The restricted masses need only
be finite on the two patches used in this comparison. -/
theorem compare (m : Measure V) {ψ : V → G} (mp : Measurable ψ)
    {B C : Set V} (fb : m B ≠ ∞) (fc : m C ≠ ∞)
    {A Y : Set G} (ma : MeasurableSet A) (my : MeasurableSet Y)
    (overlap : ∀ g : G, m (((fun x => g * ψ x) ⁻¹' Y) ∩ B) =
      m (((fun y => g⁻¹ * ψ y) ⁻¹' A) ∩ C)) :
    ν Y * m B = ν A * m C := by
  let : IsFiniteMeasure (m.restrict B) := isFiniteMeasure_restrict.mpr fb
  let : IsFiniteMeasure (m.restrict C) := isFiniteMeasure_restrict.mpr fc
  let E := (fun p : V × G => p.2 * ψ p.1) ⁻¹' Y
  let F := (fun p : V × G => p.2⁻¹ * ψ p.1) ⁻¹' A
  have me : Measurable (fun p : V × G => p.2 * ψ p.1) :=
    measurable_snd.mul (mp.comp measurable_fst)
  have mf : Measurable (fun p : V × G => p.2⁻¹ * ψ p.1) :=
    measurable_snd.inv.mul (mp.comp measurable_fst)
  have es : MeasurableSet E := me my
  have fs : MeasurableSet F := mf ma
  have he : ∀ x : V, ν (Prod.mk x ⁻¹' E) = ν Y := fun x => pull_right ν my (ψ x)
  have hf : ∀ y : V, ν (Prod.mk y ⁻¹' F) = ν A := fun y => pull_inverse ν ma (ψ y)
  have le := sections (m.restrict B) ν es (ν Y) he
  have ri := sections (m.restrict C) ν fs (ν A) hf
  rw [Measure.restrict_apply_univ] at le ri
  refine le.symm.trans ((lintegral_congr ?_).trans ri)
  intro g
  have f : Measurable (fun x : V => g * ψ x) := measurable_const.mul mp
  have h : Measurable (fun y : V => g⁻¹ * ψ y) := measurable_const.mul mp
  change m.restrict B ((fun x => g * ψ x) ⁻¹' Y) =
    m.restrict C ((fun y => g⁻¹ * ψ y) ⁻¹' A)
  rw [Measure.restrict_apply (f my), Measure.restrict_apply (h ma)]
  exact overlap g

end Butson.SheetMeasure.LocalVolume
end
