module

public import ConductorDescent.Interval.Peak.Mass
import Mathlib.Tactic.Linarith

/-!
# The trace and the sum of the squared eigenvalues
-/

public section

namespace ConductorDescent.Interval.Peak

open Finset
open scoped Classical

universe u

variable {G : Type u} [Group G] [Fintype G] {p : ℕ}

namespace Full

open Matrix
open scoped ComplexOrder

namespace Setup

variable {k : Bool → Bool → G → ℝ}

open scoped Matrix

variable (h : Setup k)
include h

private theorem signed_row (x : Bool × G) :
    ((block k ⊙ block k) *ᵥ fun y => if y.1 then (1:ℂ) else -1) x =
      (excess k x.1:ℂ) * (if x.1 then 1 else -1) := by
  rw [mulVec,dotProduct,Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [hadamard_apply,← sq,← sum_mul,h.square_row]
  rcases x with ⟨i,g⟩
  cases i <;> simp [h.square_row]

theorem nonneg : 0 ≤ excess k true + excess k false := by
  let z (y : Bool × G) : ℂ := if y.1 then 1 else -1
  have nn := (h.psd.hadamard h.psd).dotProduct_mulVec_nonneg z
  have e (x : Bool × G) :
      star (z x) * ((block k ⊙ block k) *ᵥ z) x = (excess k x.1 : ℂ) := by
    unfold z
    rw [h.signed_row]
    rcases x with ⟨i,g⟩
    cases i <;> simp
  simp only [dotProduct,Pi.star_apply,e,Fintype.sum_prod_type,Fintype.sum_bool,
    sum_const,card_univ,nsmul_eq_mul,← mul_add] at nn
  have base : 0 ≤ (Fintype.card G:ℝ) * (excess k true + excess k false) := by
    exact_mod_cast nn
  exact nonneg_of_mul_nonneg_right base (by exact_mod_cast Fintype.card_pos)

theorem cap : cost k true + cost k false ≤ 32 := by
  linarith [h.within true,h.within false,h.nonneg]

theorem trace : (block k).trace = 6 * (Fintype.card G:ℂ) := by
  simp [Matrix.trace,block,h.diagonal]
  ring

private theorem trace_row (x : Bool × G) :
    ∑ y, block k x y * block k y x =
      2 * (Fintype.card G:ℂ) + (excess k x.1 : ℂ) := by
  have e (y : Bool × G) : block k y x = block k x y := by
    have e := h.symm x.1 y.1 (x.2⁻¹*y.2)
    simpa [block] using e
  have f (y : Bool × G) : block k x y * block k y x = block k x y ^ 2 := by
    rw [e,sq]
  simp only [f,Fintype.sum_prod_type,Fintype.sum_bool,h.square_row]
  rcases x with ⟨i,g⟩
  cases i <;> simp <;> ring

theorem square_trace :
    4 * (Fintype.card G:ℝ)^2 ≤ ((block k * block k).trace).re := by
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,h.trace_row,
    Fintype.sum_prod_type,Fintype.sum_bool,sum_const,card_univ,nsmul_eq_mul]
  norm_cast
  have nn : 0 ≤ (Fintype.card G:ℝ) * (excess k true + excess k false) :=
    mul_nonneg (Nat.cast_nonneg _) h.nonneg
  simp
  linarith

end Setup

end Full

end ConductorDescent.Interval.Peak
