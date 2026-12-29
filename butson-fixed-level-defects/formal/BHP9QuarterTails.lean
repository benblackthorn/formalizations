module

public import BHP9QuarterMinus
public import BHP9QuarterProjection
public import Mathlib.Algebra.Star.Unitary
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Instances.Matrix

import BHT1StrictPeak
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecificLimits.Normed

public section

/- C is tested on the actual letter U. A minus vector of U² is fixed
   by U⁴ and hence by the whole wheel. None of the other residues can
   give the identity, even when a point lies in more than one chart. -/
noncomputable section
namespace BHP9.Packing.Quarter
open Filter MeasureTheory
open scoped Topology
open Butson.TensorScale (mass traceValue)
open Butson.TensorScale.Index (strict_peak)

variable {J : Type} [Fintype J] [DecidableEq J]

/-- The three nonidentity classes among the first four generator powers. -/
@[expose] def Tail (k : ℕ) : Prop := k = 1 ∨ k = 2 ∨ k = 3

theorem distinguishes {U : Matrix J J ℂ} (C : Minus U) (k : ℕ) (hk : Tail k) :
    ∃ v : J → ℂ, (U^4).mulVec v = v ∧ (U^k).mulVec v ≠ v := by
  obtain ⟨v,nv,h⟩ := C
  have fix : (U^4).mulVec v = v := by
    rw [show (4 : ℕ) = 2+2 by decide,pow_add,← Matrix.mulVec_mulVec,
      h,Matrix.mulVec_neg,h,neg_neg]
  have err : (U^2).mulVec v ≠ v := by
    rw [h]
    intro e
    apply nv
    funext i
    have ei : v i = -(v i) := congrFun e.symm i
    have bad : (2 : ℂ) * v i = 0 := by
      calc
        _ = v i + v i := two_mul _
        _ = -v i + v i := congrArg (fun z => z + v i) ei
        _ = 0 := neg_add_cancel _
    exact (mul_eq_zero.mp bad).resolve_left (by norm_num)
  refine ⟨v,fix,?_⟩
  rcases hk with rfl | rfl | rfl
  · rw [pow_one]
    exact fun e => err (powers U v e 2)
  · exact err
  · intro e
    have t := powers (U^3) v e 2
    rw [← pow_mul,show (3 : ℕ)*2 = 2+4 by decide,pow_add,← Matrix.mulVec_mulVec,fix] at t
    exact err t

variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
  [Nonempty J] {A : G →* Matrix J J ℂ}

theorem off_peak (ca : ∀ i j, Continuous fun x => A x i j)
    (unit : ∀ x, A x ∈ unitary (Matrix J J ℂ))
    (fixed : ∃ v : J → ℂ, v ≠ 0 ∧ ∀ x, (A x).mulVec v = v)
    (faithful : Function.Injective A) (card : Fintype.card J = 36)
    (u : G) (s : Orbit A (u^4)) (hs : Sizes s)
    (C : Minus (A u)) (k : ℕ) (hk : Tail k) (z : Circle) :
    ‖((A u)^k * s.wheel z).trace / 36‖ < 1 := by
  obtain ⟨v,hv,err⟩ := distinguishes C k hk
  rw [← map_pow] at hv
  have rot : (s.wheel z).mulVec v = v :=
    s.wheel_fixed hs (Unitary.star_mul_self_of_mem (unit _))
      (MonoidHom.id (Matrix J J ℂ)) continuous_id v hv z
  have rep : ∃ x, A x = s.wheel z := by
    obtain ⟨t,rfl⟩ := Circle.exp_surjective z
    rw [s.wheel_exp]
    exact s.present ca t
  obtain ⟨x,hx⟩ := rep
  have nz : u^k*x ≠ 1 := by
    intro h
    apply err
    calc
      _ = (A (u^k*x)).mulVec v := by
        rw [map_mul,map_pow,hx,← Matrix.mulVec_mulVec,rot]
      _ = v := by rw [h,map_one,Matrix.one_mulVec]
  have p := strict_peak A unit fixed faithful (u^k*x)
  have less : mass (traceValue A (u^k*x)) < 1 :=
    lt_of_le_of_ne p.1 (fun e => nz (p.2.mp e))
  unfold mass traceValue at less
  rw [map_mul,map_pow,hx,card] at less
  rw [show ((36 : ℕ) : ℂ) = 36 by norm_num] at less
  by_contra! h
  nlinarith only [less,h]

variable {mCircle : MeasurableSpace Circle} (ν : Measure Circle) [IsProbabilityMeasure ν]

omit [TopologicalSpace G] [CompactSpace G] [Nonempty J] in
theorem decays (U : Matrix J J ℂ) {g : G} (s : Orbit A g) (k : ℕ)
    (h : ∀ z, ‖(U^k * s.wheel z).trace / 36‖ < 1) :
    Tendsto (fun r : ℕ => Real.sqrt (r : ℝ) * (residue ν U s r k).re)
      atTop (𝓝 0) := by
  let f := fun z => (U^k * s.wheel z).trace / 36
  have c : Continuous f := (continuous_const.matrix_mul s.wheel_cont).matrix_trace.div_const _
  obtain ⟨x,_,maximal⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty c.norm.continuousOn
  let b := ‖f x‖
  have hb : 0 ≤ b := norm_nonneg _
  have sb : b < 1 := h x
  have ev (r : ℕ) : |(residue ν U s r k).re| ≤ b^r := by
    refine (Complex.abs_re_le_norm _).trans ?_
    have e := norm_integral_le_of_norm_le_const (μ := ν) (f := fun z => f z ^ r)
      (C := b^r) (Eventually.of_forall (fun z => by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (maximal (Set.mem_univ z)) r))
    rw [probReal_univ,mul_one] at e
    exact e
  have lim : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) * b^n) atTop (𝓝 0) := by
    have sq : b^2 < 1 := by nlinarith
    have t := (tendsto_pow_const_mul_const_pow_of_lt_one 1 (sq_nonneg b) sq).sqrt
    rw [Real.sqrt_zero] at t
    refine t.congr' (Eventually.of_forall ?_)
    intro n
    rw [pow_one,← pow_mul,Nat.mul_comm 2 n,pow_mul,
      Real.sqrt_mul (Nat.cast_nonneg n),Real.sqrt_sq (pow_nonneg hb n)]
  have low := lim.neg
  rw [neg_zero] at low
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le low lim ?_ ?_
  · intro n
    have t := mul_le_mul_of_nonneg_left (abs_le.mp (ev n)).1 (Real.sqrt_nonneg (n : ℝ))
    rw [mul_neg] at t
    exact t
  · intro n
    exact mul_le_mul_of_nonneg_left (abs_le.mp (ev n)).2 (Real.sqrt_nonneg (n : ℝ))

end BHP9.Packing.Quarter
end
