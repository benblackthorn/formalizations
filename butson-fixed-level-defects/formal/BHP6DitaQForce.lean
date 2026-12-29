module

public import BHP6DitaQCarrier

import BHP6DitaReal

public section

noncomputable section

namespace BHP6.Dita.Rational
open Site
open Skew (Coord)

/-- Both real and imaginary parts belong to the rational numbers. -/
@[expose] def Gaussian (c : ℂ) : Prop := ∃ a b : ℚ, c.re = (a : ℝ) ∧ c.im = (b : ℝ)

variable {c : ℂ}

theorem forced_zero (hn : ¬ Gaussian c) (t a b : ℚ)
    (ha : c.re * (t : ℝ) = (a : ℝ)) (hb : c.im * (t : ℝ) = (b : ℝ)) : t = 0 := by
  by_contra ne
  have nt : (t : ℝ) ≠ 0 := by exact_mod_cast ne
  apply hn
  refine ⟨a/t, b/t, ?_, ?_⟩
  · rw [Rat.cast_div]
    exact (eq_div_iff nt).mpr ha
  · rw [Rat.cast_div]
    exact (eq_div_iff nt).mpr hb

theorem only_line (hc : ‖c‖ = 1) (hn : ¬ Gaussian c) {Y : QVel}
    (hy : Y ∈ RationalTangent c) :
    readQ Y 1 = 0 ∧ readQ Y 2 = 0 ∧ readQ Y 3 = 0 := by
  let w := axes Y
  let z := readQ Y
  let p := evenQ Y
  obtain ⟨hp,hx⟩ := parts (norm_unit hc) ((lift_iff c Y).mpr hy)
  rw [lift_even, lift_read] at hp
  rw [lift_read] at hx
  have hx' (k : Coord) :
      (w k : ℝ) = Skew.assemble c.re (fun j => (z j : ℝ)) k := by
    rw [show (w k : ℝ) = decode (oddPart (lift Y)) k from (lift_axis Y k).symm,
      hx, decode_grid]
  have hp' (i : Site) :
      (p i o : ℝ) = symGrid c.im (fun j => (z j : ℝ)) i o :=
    congrArg (fun X : Vel => X i o) hp
  have ha := hx' .a
  have hd := hx' .d
  have he := hx' .e
  have u₁ := hp' up
  have u₂ := hp' um
  have v₁ := hp' vp
  have v₂ := hp' vm
  simp only [Skew.assemble] at ha hd he
  simp only [symGrid, Matrix.of_apply, six] at u₁ u₂ v₁ v₂
  change z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0
  refine ⟨forced_zero hn (z 1) (-z 2 - w .e / 2) ((p vm o - p vp o)/2) ?_ ?_,
    forced_zero hn (z 2) (z 1 - w .d / 2) ((p um o - p up o)/2) ?_ ?_,
    forced_zero hn (z 3) (w .a / 2) (-(p up o + p um o)/2) ?_ ?_⟩
  · push_cast
    linear_combination (1/2 : ℝ) * he
  · push_cast
    linear_combination (1/2 : ℝ) * v₁ - (1/2 : ℝ) * v₂
  · push_cast
    linear_combination (1/2 : ℝ) * hd
  · push_cast
    linear_combination (1/2 : ℝ) * u₁ - (1/2 : ℝ) * u₂
  · push_cast
    linear_combination (-1/2 : ℝ) * ha
  · push_cast
    linear_combination (1/2 : ℝ) * u₁ + (1/2 : ℝ) * u₂

end BHP6.Dita.Rational
