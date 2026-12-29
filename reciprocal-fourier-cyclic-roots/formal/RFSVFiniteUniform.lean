module

public import RFSVFiniteSpecialize
public import RFSVFiniteBound
public import RFSVFiniteKernel
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.Ideal.Span

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.FiniteFibre

open Polynomial Special

variable {B : Type*} [CommRing B] [Algebra ℂ B] [Algebra ℂ[X] B]
  [IsScalarTower ℂ ℂ[X] B]

open Filter Topology

variable [Module.Finite ℂ[X] B]

theorem bounded (x : B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ε : ℂ in 𝓝 0, ∀ χ : AtLevel ε B →ₐ[ℂ] ℂ, ‖observe χ x‖ < C := by
  have hint : IsIntegral ℂ[X] x := Algebra.IsIntegral.isIntegral x
  obtain ⟨P, hP, hx⟩ := hint
  obtain ⟨C, hc, hh⟩ := uniform_root_bound P hP
  refine ⟨C, hc, ?_⟩
  filter_upwards [hh] with ε hε
  intro χ
  have he : (observe χ).comp (algebraMap ℂ[X] B) = evalRingHom ε :=
    RingHom.ext (observe_parameter χ)
  apply hε
  rw [← he, ← Polynomial.hom_eval₂, hx, map_zero]

theorem special_power (x : B) (h : ∀ χ : AtLevel (0 : ℂ) B →ₐ[ℂ] ℂ, observe χ x = 0) :
    ∃ (n : ℕ) (y : B), x ^ n = algebraMap ℂ[X] B X * y := by
  let := level_finite B 0
  obtain ⟨n, hn⟩ := power_zero (reduceAt (0 : ℂ) B x) h
  rw [← _root_.map_pow] at hn
  have hx : x ^ n ∈ baseIdeal (0 : ℂ) B := Ideal.Quotient.eq_zero_iff_mem.mp hn
  rw [baseIdeal, parameterIdeal, map_zero, sub_zero, Ideal.mem_span_singleton] at hx
  exact ⟨n, hx⟩

/-- Uniform vanishing of character values is not vanishing in the special
ring. A power suffices and is obtained without any reducedness input. -/
theorem uniformly_small (x : B) (h : ∀ χ : AtLevel (0 : ℂ) B →ₐ[ℂ] ℂ, observe χ x = 0)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ ε : ℂ in 𝓝 0, ∀ χ : AtLevel ε B →ₐ[ℂ] ℂ, ‖observe χ x‖ < δ := by
  obtain ⟨n, y, hy⟩ := special_power x h
  obtain ⟨C, _, hb⟩ := bounded y
  have hsmall : ∀ᶠ ε : ℂ in 𝓝 0, ‖ε‖ * C < δ ^ n := by
    have hc : Continuous (fun ε : ℂ => ‖ε‖ * C) := continuous_norm.mul continuous_const
    have hz : ‖(0 : ℂ)‖ * C < δ ^ n := by rw [norm_zero, zero_mul]; exact pow_pos hδ n
    exact hc.continuousAt.eventually (gt_mem_nhds hz)
  filter_upwards [hb, hsmall] with ε hε hs
  intro χ
  have he := congrArg (observe χ) hy
  rw [_root_.map_pow, _root_.map_mul, observe_parameter, eval_X] at he
  by_contra hn
  have hpow := pow_le_pow_left₀ hδ.le (le_of_not_gt hn) n
  rw [← norm_pow, he, norm_mul] at hpow
  exact (not_le.mpr hs) (hpow.trans (mul_le_mul_of_nonneg_left (hε χ).le (norm_nonneg ε)))

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.FiniteFibre
