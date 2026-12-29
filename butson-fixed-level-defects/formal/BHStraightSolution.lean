module

public import BHStraightStatement

import BHMainPatternExtract
import BHT11PrimeMarkCoordinates
import BHC5LiteralClock
import BHP7LiteralReadout
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

public section

noncomputable section

namespace BHStraight

open BHPrintedPair.P8 (base atFirst table positive)
open BHT11Amplify (hadamard)
open BHMain.Pattern
open Butson.EightGap
open Butson.EightGap.Spin.Digits.Six (literalRoot_primitive)
open Butson.SheetMeasure.Partial (tone_neg)
open Butson.FourierLetter (tone_add)
open scoped ComplexConjugate

/- Each row pair chooses one of six column involutions. The diagonal is unused. -/
private def partner (i k j : Fin 6) : Fin 6 :=
  let index : Fin 6 → Fin 6 → Fin 6 :=
    ![![0, 0, 1, 2, 3, 4], ![0, 0, 4, 3, 2, 1],
      ![1, 4, 0, 5, 0, 2], ![2, 3, 5, 0, 4, 0],
      ![3, 2, 0, 4, 0, 5], ![4, 1, 2, 0, 5, 0]]
  ![![3, 4, 5, 0, 1, 2], ![5, 2, 1, 4, 3, 0],
    ![1, 0, 3, 2, 5, 4], ![1, 0, 4, 5, 2, 3],
    ![2, 5, 0, 4, 3, 1], ![4, 3, 5, 1, 0, 2]] (index i k) j

private theorem pairs :
    ∀ i k : Fin 6, i ≠ k → ∀ j : Fin 6,
      let p := partner i k j
      partner i k p = j ∧ p ≠ j ∧
      table i p + (-table k p) = table i j + (-table k j) + 4 := by
  decide

private theorem heights :
    ∀ i k : Fin 6, i ≠ k → ∀ j : Fin 6,
      let p := partner i k j
      generator i p - generator k p = generator i j - generator k j := by
  decide +kernel

private theorem opposite (i k j : Fin 6) (ne : i ≠ k) :
    base i j * conj (base k j) +
      base i (partner i k j) * conj (base k (partner i k j)) = 0 := by
  let z := positive 8
  have hz : IsPrimitiveRoot z 8 := literalRoot_primitive
  let f := Butson.FourierLetter.tone (q := 8) z
  have coeff (l : Fin 6) : base i l * conj (base k l) = f (table i l + (-table k l)) := by
    change f (table i l) * conj (f (table k l)) = _
    unfold f
    rw [tone_neg hz, tone_add hz]
  have turn : f 4 = -1 := Spin.Octic.fourth hz
  rw [coeff, coeff, (pairs i k ne j).2.2]
  unfold f at *
  rw [tone_add hz _ 4, turn, mul_neg_one, add_neg_cancel]

private theorem grouped_zero : Cancels base speed := by
  intro i k ne a
  refine Finset.sum_involution (fun j _ => partner i k j)
    (fun j _ => opposite i k j ne) (fun j _ _ => (pairs i k ne j).2.1) ?_
    (fun j _ => (pairs i k ne j).1)
  intro j h
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  have eq := congrArg (algebraMap ℚ ℝ) (heights i k ne j)
  simp only [map_sub] at eq
  exact eq.trans (Finset.mem_filter.mp h).2

private theorem anchored_generator :
    (∀ i, generator i 0 = 0) ∧ (∀ j, generator 0 j = 0) := by decide

private theorem tangent_generator : generator ∈ atFirst (Rat.castHom ℂ) base 0 := by
  refine ⟨rational_member grouped_zero ?_, anchored_generator⟩
  intro i k j l eq
  apply (algebraMap ℚ ℝ).injective
  rw [map_sub, map_sub]
  exact eq

private theorem integrated (c t : ℝ) : hadamard (motion (c • speed) t) := by
  have core : Core base := Spin.Digits.Six.physical literalRoot_primitive
  have flat (i j : Fin 6) :
      motion (c • speed) t i j * conj (motion (c • speed) t i j) = 1 := by
    change perturbed (base i j) _ t * conj (perturbed (base i j) _ t) = 1
    rw [ordered_phase, core.balanced.flat, sub_self]
    simp [tone]
  refine ⟨flat, ?_, ?_⟩
  · intro i
    simp_rw [flat]
    simp
  · intro i k ne
    change (∑ j, perturbed (base i j) ((c • speed) i j) t *
      conj (perturbed (base k j) ((c • speed) k j) t)) = 0
    simp only [ordered_phase, Matrix.smul_apply, smul_eq_mul, ← mul_sub]
    refine grouped (fun j => speed i j - speed k j) (fun j => base i j * conj (base k j))
      (fun j => tone (c * (speed i j - speed k j)) t) (grouped_zero i k ne) ?_
    intro j l eq
    rw [eq]

open BHP3Rect.Numbered (rows)
open Butson.LinearDephase (anchored)

/- Take the one-by-one positive real factor in the quadratic gap calculation.
   Projection to the second index recovers exactly the original six coordinates. -/
private theorem rational_line (Y : Matrix (Fin 6) (Fin 6) ℚ) :
    Y ∈ atFirst (Rat.castHom ℂ) base 0 ↔ ∃ c : ℚ, Y = c • generator := by
  constructor
  · intro hy
    let K : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ => 1
    have hk : RealHadamard K := by
      refine ⟨fun _ _ => Or.inl rfl, ?_⟩
      intro i j
      simp [K, Subsingleton.elim i j]
    let V := rows (Rat.castHom ℂ) (ordered K base) ⊓ anchored ℚ (0, 0)
    have rank : Module.finrank ℚ V = 1 := by
      have d := ((Spin.Digits.Six.literal_readout.1 K hk).2.2 (0, 0)).2.1
      rw [Fintype.card_fin] at d
      exact d
    let copy (X : Matrix (Fin 6) (Fin 6) ℚ) : Matrix (Fin 1 × Fin 6) (Fin 1 × Fin 6) ℚ :=
      Matrix.of fun i j => X i.2 j.2
    have member (X) (hx : X ∈ atFirst (Rat.castHom ℂ) base 0) : copy X ∈ V := by
      refine ⟨?_, fun i => hx.2.1 i.2, fun j => hx.2.2 j.2⟩
      intro i k ne
      have distinct : i.2 ≠ k.2 := fun h => ne (Prod.ext (Subsingleton.elim _ _) h)
      rw [Fintype.sum_prod_type]
      simpa [copy, ordered, liftK, K] using hx.1 i.2 k.2 distinct
    have nz : copy generator ≠ 0 := by
      intro e
      have bad := congrArg (fun M => M (0, 2) (0, 3)) e
      exact one_ne_zero (show (1 : ℚ) = 0 from bad)
    have eq := eq_span_singleton_of_mem_of_finrank_eq_one rank
      (member generator tangent_generator) nz
    have hy' := member Y hy
    rw [eq, Submodule.mem_span_singleton] at hy'
    obtain ⟨c, h⟩ := hy'
    exact ⟨c, Matrix.ext fun i j => congrArg (fun M => M (0, i) (0, j)) h.symm⟩
  · rintro ⟨c, rfl⟩
    have mem : generator ∈ rows (Rat.castHom ℂ) base ⊓ anchored ℚ 0 := tangent_generator
    exact (rows (Rat.castHom ℂ) base ⊓ anchored ℚ 0).smul_mem c mem

open BHT11Prime.MarkCut (project entry project_mem gauge_ordered)

/- Remove the row and column phases before taking the real span. -/
private theorem projected_line {X : Matrix (Fin 6) (Fin 6) ℝ} (h : X ∈ hull base) :
    ∃ c : ℝ, project 0 0 X = c • speed := by
  unfold hull at h
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨Y, rfl⟩ := hx
    have core : Core base := Spin.Digits.Six.physical literalRoot_primitive
    have gram : BHT11Prime.MarkCut.OffGram base :=
      fun i k ne => (core.rows i k).trans (ite_eq_right ne)
    have y := project_mem (rationalRows base) 0 0
      (gauge_ordered (Rat.castHom ℂ) gram 0) Y
    obtain ⟨c, eq⟩ := (rational_line _).mp ⟨y.1, y.2.2, y.2.1⟩
    refine ⟨algebraMap ℚ ℝ c, Matrix.ext fun i j => ?_⟩
    have h := congrArg (fun M => algebraMap ℚ ℝ (M i j)) eq
    simpa only [entry, map_sub, map_add, map_mul, Matrix.smul_apply, smul_eq_mul,
      speed, liftQ, Matrix.of_apply] using h
  | zero =>
    refine ⟨0, Matrix.ext fun i j => ?_⟩
    simp [entry]
  | add x y _ _ hx hy =>
    obtain ⟨a, ex⟩ := hx
    obtain ⟨b, ey⟩ := hy
    refine ⟨a + b, ?_⟩
    rw [add_smul, ← ex, ← ey]
    ext i j
    simp only [entry, Matrix.add_apply]
    ring
  | smul a x _ hx =>
    obtain ⟨b, eq⟩ := hx
    refine ⟨a * b, ?_⟩
    rw [← smul_smul, ← eq]
    ext i j
    simp only [entry, Matrix.smul_apply, smul_eq_mul]
    ring

/-- The unique dephased straight line through the opening matrix, at arbitrary real times. -/
theorem answer : claim := by
  refine ⟨rfl, rational_line, grouped_zero, integrated, ?_⟩
  intro X
  constructor
  · rintro ⟨col, row, l, r, lt, ortho⟩
    have straight : Straight base X := ⟨l, r, lt, fun t a b => (ortho t a b).2.2⟩
    obtain ⟨c, eq⟩ := projected_line (in_hull (straight_cancels (extract_row _) straight))
    refine ⟨c, ?_⟩
    rw [← eq]
    ext i j
    simp [entry, col, row]
  · rintro ⟨c, rfl⟩
    refine ⟨?_, ?_, 0, 1, zero_lt_one, fun t _ _ => integrated c t⟩
    · intro i
      simp [speed, anchored_generator.1]
    · intro j
      simp [speed, anchored_generator.2]

end BHStraight
end
