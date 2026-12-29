module

public import BHP3FullGauge

import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

/- The column summand omits the actual anchor (false,0), keeping
one and only one scalar freedom for constant arrays. -/
namespace BHP3Rect.Full
open Gauss Spectrum.Listed

/-- Independent row and column phase parameters with one column omitted. -/
abbrev Gauge := Marker → ℂ

/-- Column parameters extended by zero at the chosen anchor. -/
noncomputable def tail (d : Gauge) (j : Axis) : ℂ :=
  if h : j = anchor then 0 else d (.inr ⟨j,h⟩)

/-- Synthesize the gauge array with the anchored column parameter set to zero. -/
@[expose] noncomputable def veil : Gauge →ₗ[ℂ] Tape ℂ where
  toFun d := stripes (fun i => d (.inl i)) (tail d)
  map_add' d e := by
    funext p
    by_cases h : p.2 = anchor <;>
      simp [stripes,tail,h]; ring1
  map_smul' c d := by
    funext p
    by_cases h : p.2 = anchor <;>
      simp [stripes,tail,h]; ring1

private theorem sum_axis (c : ℂ) : (∑ _i : Axis, c) = 10*c := by
  rw [Finset.sum_const, Finset.card_univ, show Fintype.card Axis = 10 by decide,
    nsmul_eq_mul, Nat.cast_ofNat]

private theorem ten_live : (10 : ℂ) ≠ 0 := by
  have h : ((10 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by decide)
  simpa only [Nat.cast_ofNat] using h

theorem veil_zero {d : Gauge} (hz : W (veil d)) : d = 0 := by
  have veil_at (s : Gauge) (i j : Axis) :
      veil s (i,j) = s (.inl i) + tail s j := rfl
  have row (i : Axis) : 10 * d (.inl i) + (∑ j, tail d j) = 0 := by
    have e := hz.1 i
    simp only [veil_at, Finset.sum_add_distrib, sum_axis] at e
    exact e
  have const (i : Axis) : d (.inl i) = d (.inl anchor) :=
    mul_left_cancel₀ ten_live (add_right_cancel ((row i).trans (row anchor).symm))
  have hc : 10 * d (.inl anchor) = 0 := by
    have e := hz.2 anchor
    have ht : tail d anchor = 0 := by simp [tail]
    simpa only [veil_at, ht, add_zero, const, sum_axis] using e
  have base := (mul_eq_zero.mp hc).resolve_left ten_live
  have hr (i : Axis) : d (.inl i) = 0 := (const i).trans base
  funext m
  rcases m with (i|⟨j,hj⟩)
  · exact hr i
  · have e := hz.2 j
    have ht : tail d j = d (.inr ⟨j,hj⟩) := by rw [tail,dite_eq_right hj]
    simp only [veil_at, hr, zero_add, ht, sum_axis] at e
    exact (mul_eq_zero.mp e).resolve_left ten_live

end BHP3Rect.Full
