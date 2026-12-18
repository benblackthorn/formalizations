module

public import ConductorDescent.Applications.MiddleWord
public import ConductorDescent.Applications.MiddleScalar
public import ConductorDescent.Applications.BandFrequency
import ConductorDescent.Applications.RefinementFourier

/-!
# Constancy from the two time factors

The scalar relation on each primitive character makes the
residual constant. Nonvanishing of the other middle level is
used only when cancelling its transform.
-/

public section

namespace ConductorDescent.MiddleMasks

open Motion Crossings HeightFactors

variable {K : Type*} [Field K] [CharP K 5] {ω : K} {m p q : ResidueWord}

/-- Relations at a frequency and its reciprocal. -/
@[expose]
def Balanced (ω : K) (m p q : ResidueWord) (j : ZMod 29) : Prop :=
  Balance (hat ω j m) (hat ω (-j) m) (hat ω j p) (hat ω (-j) p)
    (hat ω j q) (hat ω (-j) q)

theorem steady (hω : IsPrimitiveRoot ω 29)
    (h : ∀ j : ZMod 29, j ≠ 0 → Balanced ω m p q j)
    (hq : ∀ j : ZMod 29, j ≠ 0 → hat ω j q ≠ 0) : Steady m p q := by
  by_contra hn
  obtain ⟨j, hj, he⟩ := detects hω hn
  have hj' : j ≠ 0 := by rcases hj with rfl | rfl <;> decide
  apply he
  simp only [residual, slope, bias, gap, trace, Refinement.hat_add, hat_product hω, hat_sub,
    hat_backward]
  rw [mul_comm (hat ω j q)]
  exact Balance.linear (h j hj') (hq j hj')

end ConductorDescent.MiddleMasks
