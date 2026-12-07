/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import HadamardCount.Statements.LatticePoints
public import HadamardCount.LatticePoints.Gaussian.CharacterOrthonormality
import Mathlib.Analysis.Complex.ExponentialBounds
import HadamardCount.LatticePoints.Gaussian.BinomialLog
import HadamardCount.LatticePoints.WeaklyStableGram
import HadamardCount.LatticePoints.Gaussian.LatticeInSubspace

/-!
# Points of a translate in a ball

The facts about the points of a translate `x + L` in a closed ball (`translateBall`) that
both the proof of Proposition 2.3 and the lattice-point estimate of the checked proof of
Theorem 3.1 use. The set is finite, and for a weakly stable lattice a ball of radius below
`1/2` holds at most one point (`weaklyStable_translateBall_small`). The dual basis
`reciprocalBasis b` has integer inner products exactly with the lattice of `b`
(`integralOn_reciprocal_iff`), so `L` is weakly stable if and only if the lattice of
`reciprocalBasis b` has weakly stable dual (`dualWeaklyStable_reciprocal_iff`). Dilation by `D⁻¹`
(`inverseDilate`) maps a `D`-weakly stable
lattice to a weakly stable one and the points of a translate in a ball of radius `r`
injectively to points in a ball of radius `r/D` (`translateBall_ncard_dilate_le`). For a
lattice in a subspace `V`, subtracting `x` and projecting onto `V` maps the points of the
translate in a ball injectively to points of the lattice in a ball of the same radius
(`ambientTranslateBall_projection`). `log_choose_polynomial_scale` bounds
`log binom(n + d, d)` for `n ≤ tU`.
-/

public section

noncomputable section
open Set Module MeasureTheory
open scoped InnerProductSpace BigOperators
namespace HadamardCount.LatticePoints
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n k:ℕ}

/-- The dual basis of `b`, as vectors of `E`: `⟨reciprocalBasis b i, x⟩` is the `i`-th
coordinate of `x` in `b`. -/
@[expose]
def reciprocalBasis (b:Basis (Fin n) ℝ E) : Basis (Fin n) ℝ E :=
  b.dualBasis.map ((LinearMap.toContinuousLinearMap : (E→ₗ[ℝ]ℝ) ≃ₗ[ℝ]
    (E→L[ℝ]ℝ)).trans
    (InnerProductSpace.toDual ℝ E).symm.toLinearEquiv)

theorem reciprocalBasis_inner (b:Basis (Fin n) ℝ E) (i:Fin n) (x:E) :
    ⟪reciprocalBasis b i,x⟫_ℝ=b.repr x i := by
  change ⟪(InnerProductSpace.toDual ℝ E).symm (LinearMap.toContinuousLinearMap (b.dualBasis i)),
    x⟫_ℝ=_
  rw [InnerProductSpace.toDual_symm_apply]
  exact b.dualBasis_apply i x

/-- `x` has integer inner products with the lattice of `reciprocalBasis b` if and only if
`x` lies in the lattice of `b`. -/
theorem integralOn_reciprocal_iff (b:Basis (Fin n) ℝ E) (x:E) :
    IntegralOnSubgroup (basisLattice (reciprocalBasis b)) x ↔
      x∈Submodule.span ℤ (Set.range b) := by
  classical
  constructor
  · intro h
    have hc (i:Fin n) : ∃m:ℤ,b.repr x i=(m:ℝ) := by
      obtain ⟨m,hm⟩ := h (reciprocalBasis b i) (Submodule.subset_span (Set.mem_range_self i))
      rw [real_inner_comm,reciprocalBasis_inner] at hm
      exact ⟨m,hm⟩
    choose m hm using hc
    change x∈(Submodule.span ℤ (Set.range b):Set E)
    rw [←range_basisIntegerMap]
    refine ⟨m,?_⟩
    apply b.equivFun.injective
    change b.equivFun (b.equivFun.symm (fun i=>(m i:ℝ)))=b.equivFun x
    ext i
    rw [b.equivFun.apply_symm_apply]
    exact (hm i).symm
  · intro h w hw
    have hx' : x∈Set.range (basisIntegerMap b.equivFunL.symm) := (range_basisIntegerMap b).symm ▸ h
    have hw' : w∈Set.range (basisIntegerMap (reciprocalBasis b).equivFunL.symm) :=
      (range_basisIntegerMap (reciprocalBasis b)).symm ▸ hw
    obtain ⟨z,rfl⟩:=hx'; obtain ⟨k,rfl⟩:=hw'
    let p:=basisIntegerMap b.equivFunL.symm z
    have hcoord (i:Fin n) : ⟪p,reciprocalBasis b i⟫_ℝ=(z i:ℝ) := by
      rw [real_inner_comm,reciprocalBasis_inner,←Basis.equivFun_apply]
      exact congrFun (b.equivFun.apply_symm_apply (fun j=>(z j:ℝ))) i
    refine ⟨∑i,k i*z i,?_⟩
    change ⟪p,(reciprocalBasis b).equivFun.symm (fun i=>(k i:ℝ))⟫_ℝ=_
    rw [Basis.equivFun_symm_apply,inner_sum]
    simp only [real_inner_smul_right,hcoord,Int.cast_sum,Int.cast_mul]

/-- The lattice of `reciprocalBasis b` has weakly stable dual if and only if the lattice of
`b` is weakly stable. -/
theorem dualWeaklyStable_reciprocal_iff (b:Basis (Fin n) ℝ E) :
    DualWeaklyStable (Submodule.span ℤ (Set.range (reciprocalBasis b))) ↔
      WeaklyStableGram 1 (Submodule.span ℤ (Set.range b)) := by
  constructor
  · intro H
    refine ⟨one_pos, fun k u hu hpos => ?_⟩
    simpa only [one_pow] using H k u (fun i => (integralOn_reciprocal_iff b _).mpr (hu i)) hpos
  · intro H k u hu hpos
    simpa only [one_pow] using H.2 k u (fun i => (integralOn_reciprocal_iff b _).mp (hu i)) hpos

/-- The points of the translate `x + L` in the closed ball of centre `c` and radius `r`. -/
@[expose]
def translateBall (L:Submodule ℤ E) (x c:E) (r:ℝ) : Set E :=
  ((fun z:E=> x+z) '' (L:Set E)) ∩ Metric.closedBall c r

theorem translateBall_finite (L:Submodule ℤ E) [DiscreteTopology L] (x c:E) (r:ℝ) :
    (translateBall L x c r).Finite := by
  have : DiscreteTopology L.toAddSubgroup := (inferInstance : DiscreteTopology L)
  have hf : (Metric.closedBall (c-x) r ∩ (L.toAddSubgroup:Set E)).Finite :=
    Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete Metric.isBounded_closedBall
      (@AddSubgroup.isClosed_of_discreteTopology _ _ _ _ _ L.toAddSubgroup inferInstance)
  apply (hf.image (fun z:E=>x+z)).subset
  rintro y ⟨⟨z,hz,rfl⟩,hball⟩
  refine ⟨z,⟨?_,hz⟩,rfl⟩
  rw [Metric.mem_closedBall,dist_eq_norm] at hball ⊢
  simpa only [show z-(c-x)=x+z-c by abel] using hball

/-- A closed ball of radius below `1/2` contains at most one point of a translate of a
weakly stable lattice. -/
theorem weaklyStable_translateBall_small {L:Submodule ℤ E} [DiscreteTopology L]
    (H:WeaklyStableGram 1 L) {x c:E} {r:ℝ} (hr:r<1/2) :
    (translateBall L x c r).ncard≤1 := by
  apply (Set.ncard_le_one (translateBall_finite L x c r)).mpr
  rintro y ⟨⟨v,hv,rfl⟩,hb⟩ y ⟨⟨w,hw,rfl⟩,hc⟩
  change x+v=x+w
  by_contra hh
  have hn : v-w≠0 := fun h => hh (congrArg (x+·) (sub_eq_zero.mp h))
  have hl := H.norm_ge_of_mem (L.sub_mem hv hw) hn
  have hdist := norm_sub_le ((x+v)-c) ((x+w)-c)
  rw [show ((x+v)-c)-((x+w)-c)=v-w by abel] at hdist
  change dist (x+v) c≤r at hb; change dist (x+w) c≤r at hc
  rw [dist_eq_norm] at hb hc
  linarith

/-- For `d > 0`, `t ≥ 1`, `U ≥ 0` and `n ≤ tU`,
`log binom(n + d, d) ≤ d(1 + log(1 + t)) + U`, as in the proof of Proposition 2.3. -/
theorem log_choose_polynomial_scale (n d:ℕ) (hd:0<d) {t U:ℝ}
    (ht:1≤t) (hU:0≤U) (hn:(n:ℝ)≤t*U) :
    Real.log (((n+d).choose d:ℕ):ℝ)≤(d:ℝ)*(1+Real.log (1+t))+U := by
  have hp : 0<(d:ℝ) := by exact_mod_cast hd
  have ht0 : 0<t := by linarith
  let z := (n:ℝ)/(d*(1+t))
  have hz : 0≤z := by dsimp [z]; positivity
  have hg : 1+(n:ℝ)/d≤(1+t)*(1+z) := by
    dsimp only [z]
    rw [mul_add,mul_one,mul_div_assoc',show (1+t)*(n:ℝ)/(d*(1+t))=(n:ℝ)/d by field_simp]
    linarith
  have hlog := Real.log_le_log (show 0<1+(n:ℝ)/d by positivity) hg
  rw [Real.log_mul (by positivity) (by positivity)] at hlog
  have hpen : (d:ℝ)*z ≤ U := by
    dsimp only [z]
    rw [show (d:ℝ)*((n:ℝ)/(d*(1+t)))=(n:ℝ)/(1+t) by field_simp]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  have hl := Real.log_le_sub_one_of_pos (show 0<1+z by positivity)
  calc
    _ ≤ (d:ℝ)*(1+Real.log (1+(n:ℝ)/d)) := log_choose_add_le n d hd
    _ ≤ (d:ℝ)*(1+Real.log (1+t)+z) := by apply mul_le_mul_of_nonneg_left _ hp.le; linarith
    _ ≤ _ := by rw [mul_add]; linarith

/-- Multiplication by `D⁻¹`, for `D > 0`. -/
@[expose]
def inverseDilate {D:ℝ} (hD:0<D) : E≃ₗ[ℝ]E :=
  LinearEquiv.smulOfNeZero ℝ E D⁻¹ (inv_ne_zero hD.ne')

omit [FiniteDimensional ℝ E] in
theorem inverseDilate_apply {D:ℝ} (hD:0<D) (x:E) : inverseDilate hD x=D⁻¹ • x := rfl

omit [FiniteDimensional ℝ E] in
theorem dilatedBasis_integer_span (b:Basis (Fin k) ℝ E) {D:ℝ} (hD:0<D) :
    Submodule.span ℤ (Set.range (b.map (inverseDilate hD))) =
      (Submodule.span ℤ (Set.range b)).map
        ((inverseDilate (E:=E) hD).toLinearMap.restrictScalars ℤ) := by
  rw [Submodule.map_span,←Set.range_comp]
  rfl

omit [FiniteDimensional ℝ E] in
theorem inverseDilate_weaklyStable (b:Basis (Fin k) ℝ E) {D:ℝ} (hD:0<D)
    (H:WeaklyStableGram D (Submodule.span ℤ (Set.range b))) :
    WeaklyStableGram 1 (Submodule.span ℤ (Set.range (b.map (inverseDilate hD)))) := by
  rw [dilatedBasis_integer_span b hD]
  exact (weaklyStableGram_iff_scale_inv hD _).mp H

theorem translateBall_ncard_dilate_le (b:Basis (Fin k) ℝ E) {D:ℝ} (hD:0<D) (x c:E) (r:ℝ) :
    (translateBall (Submodule.span ℤ (Set.range b)) x c r).ncard ≤
      (translateBall (Submodule.span ℤ (Set.range (b.map (inverseDilate hD))))
        (inverseDilate hD x) (inverseDilate hD c) (r/D)).ncard := by
  let f:=inverseDilate (E:=E) hD
  let L:=Submodule.span ℤ (Set.range b)
  let M:=Submodule.span ℤ (Set.range (b.map f))
  let S:=translateBall L x c r
  let T:=translateBall M (f x) (f c) (r/D)
  have hinc : f '' S⊆T := by
    rintro _ ⟨y,⟨⟨v,hv,rfl⟩,hball⟩,rfl⟩
    change dist (x+v) c≤r at hball
    refine ⟨⟨f v,?_,(f.map_add x v).symm⟩,?_⟩
    · change f v∈Submodule.span ℤ (Set.range (b.map f))
      rw [dilatedBasis_integer_span b hD]
      exact ⟨v,hv,rfl⟩
    · change dist (f (x+v)) (f c)≤r/D
      rw [dist_eq_norm,←map_sub,inverseDilate_apply,norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hD.le)]
      rw [dist_eq_norm] at hball
      simpa only [div_eq_inv_mul] using mul_le_mul_of_nonneg_left hball (inv_nonneg.mpr hD.le)
  exact (Set.ncard_image_of_injective S f.injective).symm ▸
    Set.ncard_le_ncard hinc (translateBall_finite M (f x) (f c) (r/D))

/-- The set is finite, and subtracting `x` and projecting onto `V` maps it injectively
into the points of `L` in the ball of centre `P_V(c - x)` and the same radius. -/
theorem ambientTranslateBall_projection (V:Submodule ℝ E) (L:Submodule ℤ V) [DiscreteTopology L]
    (x c:E) (r:ℝ) :
    (ambientTranslateBall V L x c r).Finite ∧ (ambientTranslateBall V L x c r).ncard ≤
      (translateBall L 0 (V.orthogonalProjectionOnto (c-x)) r).ncard := by
  let f : V→E := fun z=>x+(z:E)
  let S := translateBall L 0 (V.orthogonalProjectionOnto (c-x)) r
  have hinc : ambientTranslateBall V L x c r ⊆ f '' S := by
    rintro _ ⟨⟨v,hv,rfl⟩,hb⟩
    refine ⟨v,⟨⟨v,hv,zero_add v⟩,?_⟩,rfl⟩
    change dist (x+(v:E)) c≤r at hb
    rw [dist_eq_norm] at hb
    change dist v (V.orthogonalProjectionOnto (c-x))≤r
    rw [dist_eq_norm,←V.orthogonalProjectionOnto_mem_subspace_eq_self v]
    have hn := V.orthogonalProjectionOnto.le_opNorm ((v:E)-(c-x))
    rw [map_sub] at hn
    calc
      _ ≤ ‖V.orthogonalProjectionOnto‖ * ‖(v:E)-(c-x)‖ := hn
      _ ≤ 1*‖(v:E)-(c-x)‖ :=
        mul_le_mul_of_nonneg_right V.orthogonalProjectionOnto_norm_le (norm_nonneg _)
      _ = ‖x+(v:E)-c‖ := by rw [one_mul]; congr 1; abel
      _ ≤ r := hb
  have hfin : (f '' S).Finite := (translateBall_finite L _ _ r).image f
  have hf : Function.Injective f := fun a b h => Subtype.ext (add_left_cancel h)
  exact ⟨hfin.subset hinc,(Set.ncard_le_ncard hinc hfin).trans_eq
    (Set.ncard_image_of_injective S hf)⟩

/-- For `T ≥ 1`, the logarithm of `3T` is at least one. -/
theorem one_le_log_three_mul {T : ℝ} (hT : 1 ≤ T) : 1 ≤ Real.log (3 * T) := by
  have h3 : (1 : ℝ) ≤ Real.log 3 :=
    (Real.le_log_iff_exp_le (by norm_num)).mpr (by linarith [Real.exp_one_lt_d9])
  exact h3.trans (Real.log_le_log (by norm_num) (by linarith))

/-- If `M ≤ 2 binom(n + d, d)` and `0 < d ≤ B`, then `log(max(1, M))` is at most
`(A + 2B + U) log(3T)` for `T ≥ 1`, `U ≥ 0`, `n ≤ TU` and `A ≥ 1`. -/
theorem log_count_le_of_choose {n d M : ℕ} {T U A B : ℝ} (hd : 0 < d) (hT : 1 ≤ T)
    (hU : 0 ≤ U) (hn : (n : ℝ) ≤ T * U) (hbin : M ≤ 2 * (n + d).choose d)
    (hA : 1 ≤ A) (hB : (d : ℝ) ≤ B) :
    Real.log (max 1 (M : ℝ)) ≤ (A + 2 * B + U) * Real.log (3 * T) := by
  have hchoose : 1 ≤ (n + d).choose d := Nat.choose_pos (by omega)
  have hpos : 0 < (((n + d).choose d : ℕ) : ℝ) := by exact_mod_cast hchoose
  have hmax : max 1 (M : ℝ) ≤ 2 * (((n + d).choose d : ℕ) : ℝ) := by
    apply max_le
    · exact_mod_cast show 1 ≤ 2 * (n + d).choose d by omega
    · exact_mod_cast hbin
  have hlog : 1 + Real.log (1 + T) ≤ 2 * Real.log (3 * T) := by
    have hmono := Real.log_le_log (show 0 < 1 + T by linarith) (show 1 + T ≤ 3 * T by linarith)
    linarith only [hmono, one_le_log_three_mul hT]
  let Z := Real.log (3 * T)
  have hZ : 1 ≤ Z := one_le_log_three_mul hT
  have hAZ : 1 ≤ A * Z :=
    hA.trans (le_mul_of_one_le_right (zero_le_one.trans hA) hZ)
  have hBZ := mul_le_mul_of_nonneg_right hB (show 0 ≤ 2 * Z by linarith)
  have hUZ := le_mul_of_one_le_right hU hZ
  calc
    _ ≤ Real.log (2 * (((n + d).choose d : ℕ) : ℝ)) := Real.log_le_log (by positivity) hmax
    _ ≤ 1 + (d : ℝ) * (1 + Real.log (1 + T)) + U := by
      rw [Real.log_mul (by norm_num) hpos.ne']
      linarith [Real.log_two_lt_d9, log_choose_polynomial_scale n d hd hT hU hn]
    _ ≤ 1 + (d : ℝ) * (2 * Z) + U := by gcongr
    _ ≤ (A + 2 * B + U) * Z := by
      calc
        _ ≤ A * Z + B * (2 * Z) + U * Z := by linarith only [hAZ, hBZ, hUZ]
        _ = _ := by ring

end HadamardCount.LatticePoints
