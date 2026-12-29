module

public import BHP3OrderedDefects
public import BHC5BalanceTensor
public import Mathlib.Order.Filter.AtTopBot.Basic

import BHT1GaugeCut
import Mathlib.Algebra.Order.Archimedean.Defs

public section

/- Keep the real and rational row spaces separate; use the same actual
   ordered row and column anchor at each height. -/
noncomputable section
namespace BHP9.Clock
open BHP3Rect.Numbered (rows defects)
open Butson.SheetMeasure.Moments (tensor)
open Butson.SheetMeasure.Physical (Balanced balanced_tensor)
open Butson.TensorScale.Literal.GaugeCut (gauge_in)
open Butson.LinearDephase (tangent_finrank)
open Filter

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Real dimension of the full row-equation space for the chosen tensor power. -/
@[expose] def realDim (H : Matrix I I ℂ) (r : ℕ) : ℕ :=
  Module.finrank ℝ (rows Complex.ofRealHom (tensor r H))

/-- Rational dimension of the full row-equation space for the chosen tensor power. -/
@[expose] def jointDim (H : Matrix I I ℂ) (r : ℕ) : ℕ :=
  Module.finrank ℚ (rows (Rat.castHom ℂ) (tensor r H))

/-- Eventual `O(r⁻⁷)` bounds on the full and dephased rational shares with positive denominators. -/
@[expose] def Bound (H : Matrix I I ℂ) (a : ∀ r : ℕ, Fin r → I) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℕ in atTop,
    let d := defects (tensor r H) (a r)
    0 < r ∧ 0 < realDim H r ∧ 0 < d.1 ∧
    (jointDim H r : ℝ) / (realDim H r : ℝ) ≤ C / (r : ℝ)^7 ∧
    (d.2 : ℝ) / (d.1 : ℝ) ≤ C / (r : ℝ)^7

private theorem common {r E J e j g : ℕ} {C : ℝ}
    (hr : 0 < r) (hg : 0 < g) (hw : C < (r : ℝ)^7)
    (he : E = g + e) (hj : J = g + j)
    (h : (r : ℝ)^7 * (J : ℝ) ≤ C * (E : ℝ)) :
    0 < E ∧ 0 < e ∧ (J : ℝ) / E ≤ C / (r : ℝ)^7 ∧ (j : ℝ) / e ≤ C / (r : ℝ)^7 := by
  have pw : 0 < (r : ℝ)^7 := by positivity
  have pos : 0 < E := by omega
  have gap : (r : ℝ)^7 * (j : ℝ) < C * (e : ℝ) := by
    have z := h
    rw [he, hj, Nat.cast_add, Nat.cast_add, mul_add, mul_add] at z
    have strict := mul_lt_mul_of_pos_right hw (Nat.cast_pos.mpr hg : (0:ℝ) < g)
    linarith only [z,strict]
  have ep : 0 < e := by
    by_contra ne
    have er : e = 0 := by omega
    rw [er, Nat.cast_zero, mul_zero] at gap
    exact (not_lt_of_ge (mul_nonneg pw.le (Nat.cast_nonneg j))) gap
  refine ⟨pos, ep, ?_, ?_⟩
  · apply (div_le_div_iff₀ (Nat.cast_pos.mpr pos) pw).mpr
    rw [mul_comm (J : ℝ)]
    exact h
  · apply (div_le_div_iff₀ (Nat.cast_pos.mpr ep) pw).mpr
    rw [mul_comm (j : ℝ)]
    exact gap.le

theorem anchored_bound {H : Matrix I I ℂ} (hb : Balanced H) (a : ∀ r : ℕ, Fin r → I)
    (h : ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℕ in atTop,
      (r : ℝ)^7 * (jointDim H r : ℝ) ≤ C * (realDim H r : ℝ)) :
    Bound H a := by
  obtain ⟨C, hc, hs⟩ := h
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have hn' : ∀ᶠ r : ℕ in atTop, n+1 ≤ r :=
    eventually_atTop.mpr ⟨n+1, fun _ h => h⟩
  refine ⟨C,hc,?_⟩
  filter_upwards [hs, hn'] with r b hr
  have rp : 0 < r := by omega
  have h1 : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r from rp)
  have nr : (n : ℝ) ≤ r := Nat.cast_le.mpr (by omega : n ≤ r)
  have hw : C < (r : ℝ)^7 := by
    have h17 := pow_le_pow_right₀ h1 (by decide : 1 ≤ (7 : ℕ))
    rw [pow_one] at h17
    exact lt_of_lt_of_le hn (nr.trans h17)
  let : Nonempty (Fin r → I) := ⟨a r⟩
  have cg : 0 < Fintype.card (Fin r → I) := Fintype.card_pos
  have gp : 0 < 2 * Fintype.card (Fin r → I) - 1 := by omega
  have d := balanced_tensor hb r
  have e := (tangent_finrank (a r) _ (gauge_in d Complex.ofRealHom)).1
  have j := (tangent_finrank (a r) _ (gauge_in d (Rat.castHom ℂ))).1
  exact ⟨rp, common rp gp hw e j b⟩

end BHP9.Clock
end
