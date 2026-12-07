/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Statements.LatticePoints
import HadamardCount.LatticePoints.Gaussian.TranslateDilation

/-!
# Points of a translate in a ball, for a lattice in a subspace

For a lattice `L` in a subspace `V`, subtracting `t` and projecting the centre onto `V` maps
the points of the translate `t + L` in a closed ball (`ambientTranslateBall V L t c r`)
injectively into the points of `L` in a ball of the same radius in `V`
(`ambientTranslateBall_projection`). Let `A > 0`, `N ≥ 1`, `D ≥ 1` and `h ≥ 1`. For a
`D`-weakly stable lattice of rank at most `hN` and a ball of radius at most `A√N`,
`log_card_ambient_ball_le` gives `log max(1, M) ≤ (1 + (10 + 128π/log 2)A)(√h N/D) log(3√h D)`
for the point count `M`. The Lean proof of Theorem 3.1 uses this bound.
-/

public section

noncomputable section
open Set Module MeasureTheory
open scoped InnerProductSpace
namespace HadamardCount.LatticePoints
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {k:ℕ}

/-- Let `L` be the lattice of a basis of `V` with `k ≤ hN` vectors, `D`-weakly stable in
covolume form, with `A > 0`, `N ≥ 1`, `D ≥ 1` and `h ≥ 1`. A closed ball of radius
`r ≤ A√N` anywhere in `E` contains `M` points of `x + L`, where
`log max(1, M) ≤ (1 + (10 + 128π/log 2)A)(√h N/D) log(3√h D)`. -/
theorem log_card_ambient_ball_le (V:Submodule ℝ E) (b:Basis (Fin k) ℝ V) (x c:E)
    (A N D h r:ℝ) (hA:0<A) (hN:1≤N) (hD:1≤D) (hh:1≤h)
    (H:CovolumeLowerBound (Submodule.span ℤ (Set.range b)) D)
    (hk:(k:ℝ)≤h*N) (hR:r≤A*Real.sqrt N) :
    Real.log (max 1 ((ambientTranslateBall V (Submodule.span ℤ (Set.range b)) x c r).ncard:ℝ)) ≤
      (1+(10+128*Real.pi/Real.log 2)*A)*(Real.sqrt h*N/D)*Real.log (3*(Real.sqrt h*D)) := by
  let : MeasurableSpace V:=borel _
  have : BorelSpace V:=⟨rfl⟩
  have heq : finrank ℝ V=k := by simpa only [Fintype.card_fin] using finrank_eq_card_basis b
  have hn:(finrank ℝ V:ℝ)≤h*N := by rwa [heq]
  have hl:=(ambientTranslateBall_projection V (Submodule.span ℤ (Set.range b)) x c r).2
  let M:= (translateBall (Submodule.span ℤ (Set.range b)) 0
    (V.orthogonalProjectionOnto (c-x)) r).ncard
  calc
    _ ≤ Real.log (max 1 (M:ℝ)) :=
      Real.log_le_log (by positivity) (max_le_max_left _ (by exact_mod_cast hl))
    _ ≤ _ :=
      translateBall_scaled_log_of_covolume b 0 (V.orthogonalProjectionOnto (c-x))
        A N D h r hA hN hD hh H hn hR

end HadamardCount.LatticePoints
