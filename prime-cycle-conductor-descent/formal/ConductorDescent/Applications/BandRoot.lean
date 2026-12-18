module

public import ConductorDescent.Applications.BandUnitary
public import ConductorDescent.Applications.BandFactor

/-!
# A shared nonunitary root at one primitive time character

The root can be taken distinct from zero and from every
element whose seventh Frobenius conjugate is its inverse.
In particular it is different from both signs.
-/

public section

namespace ConductorDescent.HeightFactors

open Motion Crossings

open Polynomial BinaryOverlap

variable {U V : Heights} {a b : ℤ} {w : ℕ}
variable {K : Type*} [Field K] {ω : K} {j : ZMod 29}
variable [CharP K 5]

theorem Band.no_zero (h : Band U a w) (hc : RowCounts U)
    (hω : IsPrimitiveRoot ω 29) (hj : j ≠ 0) : ¬(rowPoly ω j U a).IsRoot 0 := by
  rw [IsRoot.def, ← coeff_zero_eq_eval_zero, h.coeff, Nat.cast_zero, add_zero]
  exact spectrum hω hj hc h.low h.high (by have := h.pos; omega)

/-- The selected root on a character, separate from the unitary subgroup. -/
structure Shared (P Q : K[X]) (x : K) : Prop where
  nonzero : x ≠ 0
  outside : x * Progression.bar K x ≠ 1
  first : P.IsRoot x
  second : Q.IsRoot x

theorem nonunitary [IsAlgClosed K] (hω : IsPrimitiveRoot ω 29)
    (h : Band U a w) (g : Band V b w) (hc : Counts 0 U V)
    (hi : (∃ i, a < U i ∧ U i < a + w) ∨ (∃ i, b < V i ∧ V i < b + w)) :
    ∃ j : ZMod 29, (j = 1 ∨ j = 2) ∧ ∃ D,
      Factor w (rowPoly ω j U a) (rowPoly ω j V b)
        (dualPoly ω j U a w) (dualPoly ω j V b w) D ∧
      ∃ x, D.IsRoot x ∧ Shared (rowPoly ω j U a) (rowPoly ω j V b) x := by
  obtain ⟨j, hj, D, hd⟩ := common_factor hω h g hc hi
  have hn : j ≠ 0 := by rcases hj with rfl | rfl <;> decide
  have he : ¬∀ x, D.IsRoot x → x * Progression.bar K x = 1 := by
    intro ht
    have hr := preserved _ _ ht
    apply hd.lost
    rw [← dual_eq hω hn h hc.first, ← dual_eq hω hn g hc.second]
    exact ⟨hr.trans (reciprocal_dvd _ hd.first), hr.trans (reciprocal_dvd _ hd.second)⟩
  push Not at he
  obtain ⟨x, hx, h₁⟩ := he
  have hx' := dvd_iff_isRoot.mpr hx
  have h₂ := dvd_iff_isRoot.mp (hx'.trans hd.first)
  have h₃ := dvd_iff_isRoot.mp (hx'.trans hd.second)
  refine ⟨j, hj, D, hd, x, hx, ?_, h₁, h₂, h₃⟩
  rintro rfl
  exact h.no_zero hc.first hω hn h₂

end ConductorDescent.HeightFactors
