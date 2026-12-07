/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.LatticePoints.TranslateBall
import HadamardCount.LatticePoints.Gaussian.BoundedDensity

/-!
# A binomial bound for a weakly stable lattice through covering

If the lattice `L` of the basis `b` is weakly stable, the lattice of the dual basis
`reciprocalBasis b` has weakly stable dual (`dualWeaklyStable_reciprocal_iff`). The covering
bound for that lattice then gives a binomial bound on the points of a translate `t + L` in a
closed ball of radius `r`, with degree `1 + ⌈64πr√n/log 2⌉` in dimension `n`
(`weaklyStable_translateBall_ncard`).
-/

public section

noncomputable section
open Set Module MeasureTheory
open scoped InnerProductSpace BigOperators
namespace HadamardCount.LatticePoints
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n:ℕ}

variable [MeasurableSpace E] [BorelSpace E]

/-- For a weakly stable lattice `L` of full rank in `E`, a closed ball of radius `r ≥ 0`
contains at most `2 binom(n + d, d)` points of `x + L`, where `n = dim E` and
`d = 1 + ⌈64πr√n/log 2⌉`. -/
theorem weaklyStable_translateBall_ncard (b:Basis (Fin n) ℝ E)
    (hweak:WeaklyStableGram 1 (Submodule.span ℤ (Set.range b))) (x c:E) (r:ℝ) (hr:0≤r) :
    let d:=⌈2*(2*Real.pi*r*(16*Real.sqrt (finrank ℝ E)))/Real.log 2⌉₊+1
    (translateBall (Submodule.span ℤ (Set.range b)) x c r).ncard ≤
      2*Nat.choose (finrank ℝ E+d) d := by
  classical
  let L:=Submodule.span ℤ (Set.range b)
  let S:=translateBall L x c r
  let : Fintype S := (translateBall_finite L x c r).fintype
  let ξ := fun z:S => (z:E)-c
  have hinj : Function.Injective ξ := fun u y h => Subtype.ext (sub_left_injective h)
  have hint (i j:S) : IntegralOnSubgroup (basisLattice (reciprocalBasis b)) (ξ j-ξ i) := by
    apply (integralOn_reciprocal_iff b _).mpr
    obtain ⟨u,hx,he⟩:=i.property.1; obtain ⟨y,hy,hf⟩:=j.property.1
    have hsub: ξ j-ξ i=y-u := by
      change ((j:E)-c)-((i:E)-c)=_;
      rw [←he,←hf]; change ((x+y)-c)-((x+u)-c)=y-u; abel
    exact hsub ▸ L.sub_mem hy hx
  have hn (z:S) : ‖ξ z‖≤r := by
    change ‖(z:E)-c‖≤r
    rw [←dist_eq_norm]
    exact z.property.2
  have H := translate_count_dualWeaklyStable_euclidean (reciprocalBasis b)
    ((dualWeaklyStable_reciprocal_iff b).mpr hweak) r hr ξ hinj hint hn
  change S.ncard≤_
  simpa only [Set.ncard_eq_toFinset_card',Set.toFinset_card] using H

end HadamardCount.LatticePoints
