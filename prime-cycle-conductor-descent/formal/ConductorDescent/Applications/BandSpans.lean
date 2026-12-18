module

public import ConductorDescent.Applications.BandSpectrum
import ConductorDescent.Applications.RefinementFourier
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Equal spans on both rows

A longer interval on just one side would supply all the
displacements of its full span. The corresponding single
product is nonzero at every primitive time character.
-/

public section

namespace ConductorDescent.HeightFactors

open Motion Crossings

variable {U V : Heights} {a b : ℤ} {w r : ℕ}

private theorem nonzero (h : Band U a w) (hc : RowCounts U) : outer U a w ≠ 0 := by
  have : NeZero (↑(29 : ℕ) : ZMod 5) := ⟨by decide⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot
    (AlgebraicClosure (ZMod 5)) 29
  have hw := h.pos
  have hh := spectrum hω (j := -1) (by decide) hc h.high h.low (by omega)
  have hl := spectrum hω (j := 1) (by decide) hc h.low h.high (by omega)
  intro hz
  apply mul_ne_zero hh hl
  rw [← Refinement.hat_cross hω, ← outer, hz]
  simp [hat]

private theorem at_most (h : Band U a w) (g : Band V b r)
    (hc : Counts 0 U V) : w ≤ r := by
  by_contra! hn
  apply nonzero h hc.first
  funext t
  have hw := h.pos
  have he := lag_sum hc t (fun d => if d = w then 1 else 0) (ite_eq_right (by omega))
  have hz (i) : difference V t i ≠ w := by
    have := g.limits i
    have := g.limits (i * t)
    rw [difference]
    omega
  simpa only [h.outer_eq, Pi.zero_apply, ite_eq_right (hz _),
    Finset.sum_const_zero, add_zero] using he

theorem equal_spans (h : Band U a w) (g : Band V b r) (hc : Counts 0 U V) : w = r := by
  have h' : Counts 0 V U := ⟨hc.second, hc.first, fun f hf t => by
    rw [add_comm]
    exact hc.lags f hf t⟩
  exact le_antisymm (at_most h g hc) (at_most g h h')

theorem extreme (h : Band U a w) (g : Band V b w) (hc : Counts 0 U V)
    (t : CyclicTime 29) : outer U a w t + outer V b w t = 0 := by
  rw [h.outer_eq, g.outer_eq]
  exact lag_sum hc t (fun d => if d = w then 1 else 0) (ite_eq_right (by have := h.pos; omega))

end ConductorDescent.HeightFactors
