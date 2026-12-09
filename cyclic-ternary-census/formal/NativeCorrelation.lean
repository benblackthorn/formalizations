module

public import MateNorm
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.LinearCombination

public section

namespace TernaryMate

open Finset
open scoped BigOperators QuadraticAlgebra

/-- The primitive cube root with positive imaginary part. -/
@[expose] noncomputable def root : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

private theorem root_relation : root * root + root + 1 = 0 := by
  have hr := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  apply Complex.ext <;> simp [root, Complex.mul_re, Complex.mul_im] <;> nlinarith

private theorem root_conj : star root = -1-root := by
  apply Complex.ext <;> norm_num [root]

/-- Evaluation in the complex numbers is injective on the integral coefficient algebra. -/
@[expose] noncomputable def embedding : Eis ℤ →+* ℂ where
  toFun x := x.re + x.im * root
  map_one' := by simp
  map_zero' := by simp
  map_add' x y := by simp; ring
  map_mul' x y := by
    simp
    linear_combination -((x.im:ℂ)*y.im)*root_relation

private theorem embedding_injective : Function.Injective embedding := by
  intro x y h
  change (x.re:ℂ)+(x.im:ℂ)*root = (y.re:ℂ)+(y.im:ℂ)*root at h
  have hi := congrArg Complex.im h
  have hr := congrArg Complex.re h
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  simp [root, Complex.mul_im] at hi
  simp [root, Complex.mul_re] at hr
  rw [hi] at hr
  exact QuadraticAlgebra.ext (by exact_mod_cast (add_right_cancel hr)) hi

private theorem embedding_star (x : Eis ℤ) : embedding (star x) = star (embedding x) := by
  rcases x with ⟨a,b⟩
  simp [embedding, QuadraticAlgebra.star_mk, root_conj]
  ring

private theorem embedding_letter (e : ZMod 3) : embedding (letter e) = root^e.val := by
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

/-- The complex lag equation of the paper, on the ordinary cyclic clock. -/
@[expose] noncomputable def complexLag {n : ℕ} [NeZero n] (a : ZMod n → ZMod 3) (s : ZMod n) : ℂ :=
  ∑ j, root^(a j).val * star (root^(a (j+s)).val)

theorem native_iff {n : ℕ} [NeZero n] (a b : ZMod n → ZMod 3) :
    IsPair a b ↔ ∀ s : ZMod n, s≠0 → complexLag a s + complexLag b s = -2 := by
  have lag_eq (w : ZMod n → ZMod 3) (s : ZMod n) :
      embedding (lag w s) = complexLag w s := by
    simp [lag,complexLag, map_sum, embedding_star, embedding_letter]
  constructor
  · intro h s hs
    have hm := congrArg embedding (h s hs)
    simpa only [map_add, map_neg, map_ofNat, lag_eq] using hm
  · intro h s hs
    apply embedding_injective
    simpa only [map_add, map_neg, map_ofNat, lag_eq] using h s hs

end TernaryMate
