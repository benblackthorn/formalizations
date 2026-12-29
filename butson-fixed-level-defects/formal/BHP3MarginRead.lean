module

public import BHP3MarginBalance
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Dimension.Constructions

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

public section

/- The 19 margin covectors vanish on all nongauge slots. Surjection
and the exact count 19 imply injectivity on the remaining coordinates. -/
namespace BHP3Rect.Spectrum.Listed
open BHP3Rect.Gauss

/-- Eigenvector positions with the label for row and column phases. -/
abbrev OnSlot := {i : Pack // addressOf i = gauge}
/-- Eigenvector positions left after discarding the gauge label. -/
abbrev OffSlot := {i : Pack // addressOf i ≠ gauge}

/-- Linear extension by zero outside the selected subset. -/
noncomputable def pad (p : Pack → Prop) [DecidablePred p] :
    ({i // p i} → ℂ) →ₗ[ℂ] (Pack → ℂ) where
  toFun v i := if h : p i then v ⟨i,h⟩ else 0
  map_add' v w := by
    funext i
    by_cases h : p i <;> simp [h]
  map_smul' c v := by
    funext i
    by_cases h : p i <;> simp [h]

theorem pad_entry (p : Pack → Prop) [DecidablePred p] (v : {i // p i} → ℂ) (i : Pack) :
    pad p v i = if h : p i then v ⟨i,h⟩ else 0 := by rfl

/-- Restriction to the unit-eigenvalue positions. -/
noncomputable def readOn (x : Pack → ℂ) : OnSlot → ℂ := fun i => x i.val

/-- Apply the margin map after extending gauge coordinates by zero. -/
noncomputable def onMargins (K : Matrix Marker Pack ℂ) : (OnSlot → ℂ) →ₗ[ℂ] (Marker → ℂ) :=
  (Matrix.toLin' K).comp (pad (fun i => addressOf i = gauge))

variable {K : Matrix Marker Pack ℂ}

theorem replay (hk : ∀ m i, addressOf i ≠ gauge → K m i = 0) (x : Pack → ℂ) :
    onMargins K (readOn x) = K.mulVec x := by
  funext m
  change (∑ i : Pack, K m i * pad (fun j => addressOf j = gauge) (readOn x) i) =
    ∑ i : Pack, K m i * x i
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : addressOf i = gauge
  · simp [pad_entry, h, readOn]
  · rw [hk m i h, zero_mul, zero_mul]

theorem exact_margin (hk : ∀ m i, addressOf i ≠ gauge → K m i = 0)
    (hs : Function.Surjective K.mulVec) :
    Function.Injective (onMargins K) := by
  have hcard : Module.finrank ℂ (OnSlot → ℂ) = Module.finrank ℂ (Marker → ℂ) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      gauge_card, marker_card]
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := onMargins K) hcard).mpr
  intro y
  obtain ⟨x,hx⟩ := hs y
  exact ⟨readOn x,(replay hk x).trans hx⟩

theorem kernel_margin (hk : ∀ m i, addressOf i ≠ gauge → K m i = 0)
    (hs : Function.Surjective K.mulVec) (x : Pack → ℂ) :
    K.mulVec x = 0 ↔ ∀ i, addressOf i = gauge → x i = 0 := by
  rw [← replay hk]
  constructor
  · intro h i hi
    have e : readOn x = 0 := exact_margin hk hs (h.trans (map_zero _).symm)
    exact congrFun e ⟨i,hi⟩
  · intro h
    have e : readOn x = 0 := funext fun i => h i.val i.property
    rw [e, map_zero]

end BHP3Rect.Spectrum.Listed
