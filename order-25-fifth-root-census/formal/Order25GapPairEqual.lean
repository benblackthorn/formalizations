module

public import Order25GapPairIntertwine
public import Order25GapPairDescent

public section

/- Only a single prescribed clock is transported in this equivalence. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Gauge

theorem one_fixed (x : Modes) : x ∈ oneClock true ↔ shift 1 x ∈ oneClock false := by
  rw [one_iff,one_iff,← intertwine 1 (by decide)]
  exact ⟨fun e => congrArg (shift 1) e,fun e => (shift 1).injective e⟩

/-- Rephase the modes to identify the two primary fixed spaces linearly. -/
def oneSamples : ↥(oneClock true) ≃ₗ[ℂ] ↥(oneClock false) where
  toFun x := ⟨shift 1 x.val,(one_fixed x.val).mp x.property⟩
  invFun x := ⟨(shift 1).symm x.val,by
    rw [one_fixed,(shift 1).apply_symm_apply]
    exact x.property⟩
  left_inv x := Subtype.ext ((shift 1).symm_apply_apply x.val)
  right_inv x := Subtype.ext ((shift 1).apply_symm_apply x.val)
  map_add' x y := Subtype.ext (map_add (shift 1) x.val y.val)
  map_smul' c x := Subtype.ext (map_smul (shift 1) c x.val)

theorem same_real :
    fullDim Complex.ofRealHom (board true 1) = fullDim Complex.ofRealHom (board false 1) :=
  (scalar_descent true).1.trans
    (oneSamples.finrank_eq.trans (scalar_descent false).1.symm)

end LegendrePairs.Order25.FifthCensus.GapPair.Gauge
end
