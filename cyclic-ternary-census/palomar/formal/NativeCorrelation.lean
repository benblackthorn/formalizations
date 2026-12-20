module

public import MateNorm
public import CensusDefinitions
import Mathlib.Tactic.LinearCombination

public section

namespace TernaryMate

open Finset
open scoped BigOperators QuadraticAlgebra

private theorem root_relation : Census.omega * Census.omega + Census.omega + 1 = 0 := by
  have hr := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  apply Complex.ext <;> simp [Census.omega, Complex.mul_re, Complex.mul_im] <;> nlinarith

private theorem root_conj : star Census.omega = -1-Census.omega := by
  apply Complex.ext <;> norm_num [Census.omega]

/-- Evaluation in the complex numbers is injective on the integral coefficient algebra. -/
@[expose] noncomputable def embedding : Eis ℤ →+* ℂ where
  toFun x := x.re + x.im * Census.omega
  map_one' := by simp
  map_zero' := by simp
  map_add' x y := by simp; ring
  map_mul' x y := by
    simp
    linear_combination -((x.im:ℂ)*y.im)*root_relation

private theorem embedding_injective : Function.Injective embedding := by
  intro x y h
  change (x.re:ℂ)+(x.im:ℂ)*Census.omega = (y.re:ℂ)+(y.im:ℂ)*Census.omega at h
  have hi := congrArg Complex.im h
  have hr := congrArg Complex.re h
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  simp [Census.omega, Complex.mul_im] at hi
  simp [Census.omega, Complex.mul_re] at hr
  rw [hi] at hr
  exact QuadraticAlgebra.ext (by exact_mod_cast (add_right_cancel hr)) hi

private theorem embedding_star (x : Eis ℤ) : embedding (star x) = star (embedding x) := by
  rcases x with ⟨a,b⟩
  simp [embedding, QuadraticAlgebra.star_mk, root_conj]
  ring

private theorem embedding_letter (e : ZMod 3) : embedding (letter e) = Census.omega^e.val := by
  rcases (by decide : ∀ d : ZMod 3, d=0 ∨ d=1 ∨ d=2) e with rfl | rfl | rfl
  · rw [show (0 : ZMod 3).val = 0 by rfl, pow_zero]
    change embedding 1 = 1
    exact map_one _
  · rw [show (1 : ZMod 3).val = 1 by rfl, pow_one]
    norm_num [embedding, letter]
  · have e : (2 : ZMod 3).val = 2 := rfl
    rw [e]
    have h2 : letter (R := ℤ) (2 : ZMod 3) = ⟨-1,-1⟩ := rfl
    rw [h2]
    simp [embedding]
    linear_combination -root_relation

theorem native_iff {n : ℕ} [NeZero n] (a b : ZMod n → ZMod 3) :
    IsPair a b ↔ ∀ s : ZMod n, s≠0 → Census.lag a s + Census.lag b s = -2 := by
  have lag_eq (w : ZMod n → ZMod 3) (s : ZMod n) :
      embedding (lag w s) = Census.lag w s := by
    simp [lag,Census.lag, map_sum, embedding_star, embedding_letter]
  constructor
  · intro h s hs
    have hm := congrArg embedding (h s hs)
    simpa only [map_add, map_neg, map_ofNat, lag_eq] using hm
  · intro h s hs
    apply embedding_injective
    simpa only [map_add, map_neg, map_ofNat, lag_eq] using h s hs

end TernaryMate

namespace Census

/-- The energy of a word counts its letters. -/
theorem integralLag_zero {n : ℕ} [NeZero n] (a : Word n) :
    integralLag a 0 = (n : IntegralEisenstein) := by
  change TernaryMate.lag (R := ℤ) a 0 = (n : IntegralEisenstein)
  rw [TernaryMate.lag_zero, ZMod.card]

/-- Recover the full integral correlation, including zero lag, from the pair equations. -/
theorem pair_integralLag {n : ℕ} [NeZero n] {a b : Word n} (h : Pair a b) (s : ZMod n) :
    integralLag a s + integralLag b s = if s = 0 then 2 * (n : IntegralEisenstein) else -2 := by
  by_cases hs : s = 0
  · subst s
    rw [ite_eq_left rfl, integralLag_zero, integralLag_zero, two_mul]
  · rw [ite_eq_right hs]
    exact (TernaryMate.native_iff a b).mpr h s hs

end Census
