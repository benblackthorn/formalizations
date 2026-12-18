module

public import ConductorDescent.Applications.SignedResidues
import ConductorDescent.Applications.DilationAngles
import ConductorDescent.Applications.IntegerRanges

/-!
# The sparse lift at order 125

The two ranges in the arithmetic certificate give ordinary equalities
of sums, so the general result on centered integers applies.
-/

public section

namespace ConductorDescent.AngleTests

private theorem lift_sums {T : Finset ℕ} (hf : Fits T) : Dilation.Lifts 125 T := by
  obtain ⟨k, _, hk⟩ := hf
  have h {x : ℤ} (hx : Dilation.Admits 125 (scale k) T x) : allowed k x.natAbs = true := by
    rcases hx with rfl | ⟨i, hi, he⟩
    · simp [allowed]
    rw [he]
    exact hk i hi
  refine ⟨scale k, by unfold scale; omega, by unfold scale; omega,
    fun x y z w hx hy hz hw he => ?_⟩
  have hd : (125 : ℤ) ∣ x - z - (w - y) := by omega
  have := no_wrap (h hx) (h hz) (h hw) (h hy) hd
  omega

/-- An admissible multiplier gives real lifts respecting all pairwise ratios. -/
theorem compatible {ζ : ℂ} {S : Finset ℂ} (hζ : IsPrimitiveRoot ζ 125)
    (hS : ∀ x ∈ S, x ^ 125 = 1) (hf : Fits (support ζ S)) :
    ∃ d : ℕ, 0 < d ∧ d < 125 ∧ ∃ h : ℂ → ℝ, CompatibleAngles S d h :=
  Dilation.compatible hζ hS (lift_sums hf)

end ConductorDescent.AngleTests
