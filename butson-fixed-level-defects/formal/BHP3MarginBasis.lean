module

public import BHP3MarginSynthesis

public section

/- Delete exactly the coordinates whose value is 1. The reduced
basis conjugates the restricted, still physical, linear map. -/
namespace BHP3Rect.Spectrum.Listed
open BHP3Rect.Gauss

variable {A : Matrix Site Site ℂ} {E : Matrix Site Pack ℂ}
  {D : Matrix Pack Site ℂ} {μ : Pack → ℂ}

/-- Coordinates on the zero-margin subspace from all eigenvectors outside the gauge. -/
noncomputable def centerBasis (hm : margins * A = margins)
    (hED : E * D = 1) (hDE : D * E = 1) (he : A * E = E * Matrix.diagonal μ)
    (oneSlot : ∀ i, μ i = 1 ↔ addressOf i = gauge) :
    (OffSlot → ℂ) ≃ₗ[ℂ] centered where
  toFun x := ⟨E.mulVec (insertOff x),
    (mem_centered _).mpr ((synth_W hm hED he oneSlot _).mpr (no_gauge x))⟩
  invFun y := readOff (D.mulVec y.val)
  left_inv x := by
    change readOff (D.mulVec (E.mulVec (insertOff x))) = x
    rw [Matrix.mulVec_mulVec, hDE, Matrix.one_mulVec, get_off]
  right_inv y := by
    apply Subtype.ext
    change E.mulVec (insertOff (readOff (D.mulVec y.val))) = y.val
    have hy := (analyze_W hm hED he oneSlot y.val).mp ((mem_centered _).mp y.property)
    rw [put_off hy, Matrix.mulVec_mulVec, hED, Matrix.one_mulVec]
  map_add' x y := by
    apply Subtype.ext
    change E.mulVec (insertOff (x+y)) = E.mulVec (insertOff x) + E.mulVec (insertOff y)
    rw [map_add, Matrix.mulVec_add]
  map_smul' c x := by
    apply Subtype.ext
    change E.mulVec (insertOff (c • x)) = c • E.mulVec (insertOff x)
    rw [map_smul, Matrix.mulVec_smul]

/-- Diagonal operator restricted to positions away from the unit eigenvalue. -/
@[expose] noncomputable def restrictedD (v : Pack → ℂ) : Matrix OffSlot OffSlot ℂ :=
  Matrix.diagonal (fun i => v i.val)

theorem pad_diagonal (v : Pack → ℂ) (x : OffSlot → ℂ) :
    (Matrix.diagonal v).mulVec (insertOff x) =
      insertOff ((restrictedD v).mulVec x) := by
  funext i
  by_cases h : addressOf i = gauge
  · rw [Matrix.mulVec_diagonal, no_gauge x i h, mul_zero, no_gauge _ i h]
  · simp [restrictedD, Matrix.mulVec_diagonal, insertOff, pad_entry, h]

theorem center_action (hm : margins * A = margins)
    (hED : E * D = 1) (hDE : D * E = 1) (he : A * E = E * Matrix.diagonal μ)
    (oneSlot : ∀ i, μ i = 1 ↔ addressOf i = gauge) (x : OffSlot → ℂ) :
    restrictW A hm (centerBasis hm hED hDE he oneSlot x) =
      centerBasis hm hED hDE he oneSlot ((restrictedD μ).mulVec x) := by
  apply Subtype.ext
  change A.mulVec (E.mulVec (insertOff x)) = E.mulVec (insertOff ((restrictedD μ).mulVec x))
  rw [Matrix.mulVec_mulVec, he, ← Matrix.mulVec_mulVec, pad_diagonal]

end BHP3Rect.Spectrum.Listed
