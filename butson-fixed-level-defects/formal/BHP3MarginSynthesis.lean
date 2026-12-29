module

public import BHP3MarginRead

public section

/- Both directions matter. The actual centered predicate is a
constraint on Site, and the zero coordinates are read by D, not E. -/
namespace BHP3Rect.Spectrum.Listed
open BHP3Rect.Gauss

variable {A : Matrix Site Site ℂ} {E : Matrix Site Pack ℂ}
  {D : Matrix Pack Site ℂ} {μ : Pack → ℂ}

theorem synth_W (hm : margins * A = margins) (hED : E * D = 1)
    (he : A * E = E * Matrix.diagonal μ)
    (oneSlot : ∀ i, μ i = 1 ↔ addressOf i = gauge) (x : Pack → ℂ) :
    W (E.mulVec x) ↔ ∀ i, addressOf i = gauge → x i = 0 := by
  rw [← zero_iff, Matrix.mulVec_mulVec]
  exact kernel_margin (margin_support hm he oneSlot) (margin_onto hED) x

theorem analyze_W (hm : margins * A = margins) (hED : E * D = 1)
    (he : A * E = E * Matrix.diagonal μ)
    (oneSlot : ∀ i, μ i = 1 ↔ addressOf i = gauge) (x : Site → ℂ) :
    W x ↔ ∀ i, addressOf i = gauge → D.mulVec x i = 0 := by
  have h := synth_W hm hED he oneSlot (D.mulVec x)
  rw [Matrix.mulVec_mulVec, hED, Matrix.one_mulVec] at h
  exact h

/-- Arrays with zero margins, presented as a kernel. -/
noncomputable def centered : Submodule ℂ (Site → ℂ) :=
  LinearMap.ker (Matrix.toLin' margins)

theorem mem_centered (x : Site → ℂ) : x ∈ centered ↔ W x :=
  zero_iff x

theorem stays (hm : margins * A = margins) {x : Site → ℂ} (hx : x ∈ centered) :
    A.mulVec x ∈ centered := by
  change margins.mulVec (A.mulVec x) = 0
  rw [Matrix.mulVec_mulVec, hm]
  exact hx

/-- Restrict a margin-preserving operator to the kernel of the margin map. -/
@[expose] noncomputable def restrictW (A : Matrix Site Site ℂ) (hm : margins * A = margins) :
    centered →ₗ[ℂ] centered where
  toFun x := ⟨A.mulVec x.val, stays hm x.property⟩
  map_add' x y := Subtype.ext (Matrix.mulVec_add A x.val y.val)
  map_smul' c x := Subtype.ext (Matrix.mulVec_smul A c x.val)

/-- Extend coefficients outside the gauge by zero on the gauge positions. -/
@[expose] noncomputable def insertOff : (OffSlot → ℂ) →ₗ[ℂ] (Pack → ℂ) :=
  pad (fun i => addressOf i ≠ gauge)

/-- Restrict a coefficient array to the positions outside the gauge. -/
noncomputable def readOff (x : Pack → ℂ) : OffSlot → ℂ := fun i => x i.val

theorem no_gauge (x : OffSlot → ℂ) :
    ∀ i, addressOf i = gauge → insertOff x i = 0 := by
  intro i h
  simp [insertOff, pad_entry, h]

theorem put_off {x : Pack → ℂ} (h : ∀ i, addressOf i = gauge → x i = 0) :
    insertOff (readOff x) = x := by
  funext i
  by_cases hi : addressOf i = gauge
  · exact (no_gauge _ i hi).trans (h i hi).symm
  · simp [insertOff, pad_entry, hi, readOff]

theorem get_off (x : OffSlot → ℂ) : readOff (insertOff x) = x := by
  funext i
  simp [readOff, insertOff, pad_entry, i.property]

end BHP3Rect.Spectrum.Listed
