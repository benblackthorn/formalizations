module

public import ConductorDescent.Interval.BasisCompare

/-!
# Integral comparison vectors up to a seventh root

At the short endpoint we can afford a factor of seven
in the target of the integral system. Recovering the
seventh powers of the labels will suffice for descent
to an alphabet of order forty-nine.
-/

public section

namespace ConductorDescent.Interval.FortyNine

universe u v

open Boundary Finset Labels Motion ConductorDescent.Interval.Basis
open scoped Classical

variable {k : ℕ} {I : Type} [Fintype I] {f : Place → Label k}

/-- The sevenfold labels are a linear combination of integral solutions,
with coefficients divisible by seven in the alphabet. -/
@[expose]
def Loose (f : Place → Label k) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (v : I → Place → ℤ) (c : I → Label k),
    (∀ i, Fits f (v i)) ∧ ∀ j, 7 • (∑ i, v i j • c i) = (7 : ℕ) • f j

theorem relaxed (s : Spanned 7 f) : Loose f := by
  obtain ⟨J, _, v, c, good, eq⟩ := s
  refine ⟨J, inferInstance, v, (7 : ℕ) • c, good, fun j => ?_⟩
  rw [← eq, smul_sum]
  simp only [Pi.smul_apply, smul_sum, smul_comm (7 : ℕ) (v _ _)]

theorem zero (h : ∀ i, (7 : ℕ) • f i = 0) : Loose f := by
  refine ⟨Empty, inferInstance, Empty.elim, Empty.elim, fun i => i.elim, fun j => ?_⟩
  simp [h]

theorem restore {x : I → Label k} {a : Place → Row I}
    (eq : ∀ i, eval (a i) x = f i)
    (gen : Generated 7 (Comparison a x) ((7 : ℕ) • x)) : Loose f := by
  obtain ⟨J, _, v, c, ok, cols⟩ := gen
  refine ⟨J, inferInstance, fun j t => eval (a t) (v j), c, fun j s t d => ?_, fun t => ?_⟩
  · have test : Comparison a x (edge a s - edge a t) := by
      refine ⟨⟨s, t, rfl⟩, ?_⟩
      rw [eval_sub, eval_edge, eval_edge, funext eq, d, sub_self]
    have e := ok j _ test
    rwa [eval_sub, eval_edge, eval_edge, sub_eq_zero] at e
  rw [← eval_columns, ← eq]
  unfold eval
  rw [smul_sum, smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_comm (7 : ℕ), cols, Pi.smul_apply, smul_comm]

end ConductorDescent.Interval.FortyNine
