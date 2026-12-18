module

public import ConductorDescent.Interval.BasisBlock

/-!
# Combining independent systems

When no nonzero difference is common to the rows, an integral solution
on either side extends by zero to the pooled system.
-/

public section

namespace ConductorDescent.Interval.Basis

universe u v

open Boundary Finset Labels Motion Matrix
open scoped Classical

variable {k p : ℕ} {x y : Fin 3 → Label k}

/-- Every common difference of the two rows is zero. -/
@[expose]
def Separate (x y : Fin 3 → Label k) : Prop :=
  ∀ e f : Ends, gap x e.1 e.2 = gap y f.1 f.2 → gap x e.1 e.2 = 0

private theorem combine {v w : Fin 3 → ℤ} (h : Separate x y)
    (a : ∀ r, Block x r → eval r v = 0) (b : ∀ r, Block y r → eval r w = 0) :
    Fits (pair x y) (pair v w) := by
  have cross (e f : Ends) (eq : gap x e.1 e.2 = gap y f.1 f.2) :
      gap v e.1 e.2 = gap w f.1 f.2 :=
    (zero_gap a e (h e f eq)).trans (zero_gap b f (eq.symm.trans (h e f eq))).symm
  rintro (s | s) (t | t) e
  · exact respects a s t e
  · exact cross s t e
  · exact (cross t s e.symm).symm
  · exact respects b s t e

theorem Separate.span (h : Separate x y) (lo : 11 ≤ k.minFac)
    (a : ∀ i, ∃ t, p • t = x i) (b : ∀ i, ∃ t, p • t = y i) :
    Spanned p (pair x y) := by
  obtain ⟨I, _, v, c, vo, cv⟩ := single lo a
  obtain ⟨J, _, w, d, wo, dw⟩ := single lo b
  refine ⟨I ⊕ J, inferInstance, Sum.elim (fun i => pair (v i) 0) (fun j => pair 0 (w j)),
    Sum.elim c d, ?_, ?_⟩
  · rintro (i | j)
    · exact combine h (vo i) (fun r _ => by simp [eval])
    exact combine h (fun r _ => by simp [eval]) (wo j)
  rintro (i | j)
  · simpa [Fintype.sum_sum_type, pair] using cv i
  simpa [Fintype.sum_sum_type, pair] using dw j

end ConductorDescent.Interval.Basis
