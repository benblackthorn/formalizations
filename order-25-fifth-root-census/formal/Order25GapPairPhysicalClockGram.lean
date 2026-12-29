module

public import Order25GapPairPhysicalTickets
import Order25LinesEntries
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! If A is a Butson exponent table, so is uA for every nonzero u in F₅. -/

public section

namespace LegendrePairs.Order25.FifthCensus.GapPair

open scoped ComplexConjugate

/-- All nonzero fifth-root clocks of the same original Butson array are
Butson, without assuming a chart. This uses one rational ordered Gram
residual and then the same four coefficients at each other clock. -/
theorem physical_clock_butson (A : GapData.EMatrix)
    (h : GapData.isButson A) (u : F) (hu : u ≠ 0) :
    GapData.isButson (fun i j => u * A i j) := by
  classical
  refine ⟨fun i j => Lines.tone_fifth (u * A i j), ?_⟩
  intro i l
  by_cases hil : i = l
  · subst l
    change (∑ j : Axis, Lines.tone (u * A i j) * conj (Lines.tone (u * A i j))) =
      if i = i then (25 : ℂ) else 0
    simp only [Lines.tone_unit, ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, Lines.axis_card, Nat.cast_ofNat]
  · let V : GapData.Motion ℚ := fun x _ => if x = i then 1 else 0
    have read (w : F) :
        GapData.residual (fun x y => w * A x y) V i l =
          ∑ j : Axis, Lines.tone (w * A i j) * conj (Lines.tone (w * A l j)) := by
      unfold GapData.residual
      refine Finset.sum_congr rfl fun j _ => ?_
      change Lines.tone (w * A i j - w * A l j) *
        algebraMap ℚ ℂ (V i j - V l j) = _
      simp only [V, ite_true, ite_eq_right (Ne.symm hil), sub_zero, map_one, mul_one]
      rw [Lines.tone_sub]
    have h1 : GapData.residual (fun x y => (1 : F) * A x y) V i l = 0 := by
      rw [read]
      simpa only [one_mul, GapData.entries, ite_eq_right hil] using h.2 i l
    have hc := (physical_rational_row A V i l 1 (by decide)).mp h1
    have hw := (physical_rational_row A V i l u hu).mpr hc
    rw [read] at hw
    simpa only [GapData.entries, ite_eq_right hil] using hw

end LegendrePairs.Order25.FifthCensus.GapPair
