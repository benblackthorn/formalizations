/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.LatticePoints.TranslateBall
import HadamardCount.LatticePoints.Gaussian.TranslateScaled
import HadamardCount.LatticePoints.Gaussian.GramCovolume

/-!
# Scaling a D-weakly stable lattice

For `D > 0`, dilation by `D⁻¹` (`inverseDilate`, in `TranslateBall`) maps a
`D`-weakly stable lattice to a weakly stable lattice. It sends the points of `t + L`
in a ball of radius `R` injectively into the image translate in a ball of radius `R/D`.
Let `A > 0`, `N ≥ 1`, `D ≥ 1` and `h ≥ 1`. If the lattice has rank at most `hN`
and the ball has radius at most `A√N`, the bound of `TranslateScaled` gives
`log max(1, M) ≤ (1 + (10 + 128π/log 2)A)(√h N/D) log(3√h D)` for the point count `M`.
-/

public section

noncomputable section
open Set Module MeasureTheory
open scoped InnerProductSpace BigOperators
namespace HadamardCount.LatticePoints
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {k:ℕ}

variable [MeasurableSpace E] [BorelSpace E]

/-- Let `L` be a lattice of full rank in `E`, `D`-weakly stable in covolume form, with
`dim E ≤ hN`, `A > 0`, `N ≥ 1`, `D ≥ 1` and `h ≥ 1`. A closed ball of radius `r ≤ A√N`
contains `M` points of `x + L`, where
`log max(1, M) ≤ (1 + (10 + 128π/log 2)A)(√h N/D) log(3√h D)`. -/
theorem translateBall_scaled_log_of_covolume (b:Basis (Fin k) ℝ E) (x c:E)
    (A N D h r:ℝ) (hA:0<A) (hN:1≤N) (hD:1≤D) (hh:1≤h)
    (H:CovolumeLowerBound (Submodule.span ℤ (Set.range b)) D)
    (hn:(finrank ℝ E:ℝ)≤h*N) (hR:r≤A*Real.sqrt N) :
    Real.log (max 1 ((translateBall (Submodule.span ℤ (Set.range b)) x c r).ncard:ℝ)) ≤
      (1+(10+128*Real.pi/Real.log 2)*A)*(Real.sqrt h*N/D)*Real.log (3*(Real.sqrt h*D)) := by
  let hD0:0<D:=by linarith
  let f:=inverseDilate (E:=E) hD0
  let M:=Submodule.span ℤ (Set.range (b.map f))
  have hM := inverseDilate_weaklyStable b hD0
    ((weaklyStableGram_iff_covolumeLowerBound _ _).mpr ⟨hD0, H⟩)
  let S:=translateBall (Submodule.span ℤ (Set.range b)) x c r
  let T:=translateBall M (f x) (f c) (A*Real.sqrt N/D)
  have hle : S.ncard≤T.ncard := by
    apply (translateBall_ncard_dilate_le b hD0 x c r).trans
    apply Set.ncard_le_ncard _ (translateBall_finite M _ _ _)
    intro y hy
    exact ⟨hy.1,hy.2.trans (div_le_div_of_nonneg_right hR hD0.le)⟩
  calc
    _ ≤ Real.log (max 1 (T.ncard:ℝ)) :=
      Real.log_le_log (by positivity) (max_le_max_left _ (by exact_mod_cast hle))
    _ ≤ _ := weaklyStable_translateBall_scaled_log (b.map f) hM (f x)
      (f c) A N D h hA hN hD hh hn

end HadamardCount.LatticePoints
