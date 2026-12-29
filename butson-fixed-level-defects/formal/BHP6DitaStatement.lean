module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Span.Defs

public section

noncomputable section

namespace BHP6.Dita
open Complex
open scoped BigOperators ComplexConjugate Classical

/-- Six positions of the displayed Diţă matrix, starting with the dephasing origin. -/
inductive Site
  | o | up | s | um | vp | vm
  deriving DecidableEq

open Site

/-- The six positions over which each row equation is summed. -/
@[expose] def positions : Finset Site := {o, up, s, um, vp, vm}

/-- Complex square matrices indexed by the six positions of the family. -/
abbrev Mat := Matrix Site Site ℂ

/-- Assign six values in the row and column order of the displayed matrix. -/
@[expose] def six {α : Type} (a b c d e f : α) : Site → α
  | o => a
  | up => b
  | s => c
  | um => d
  | vp => e
  | vm => f

/-- The matrix `D₆(c)` in the parametrization of Proposition 6. -/
@[expose] def board (c : ℂ) : Mat := Matrix.of <| six
  (six 1 1 1 1 1 1)
  (six 1 (-1) I (-I) (-I*c) (I*c))
  (six 1 I (-1) I (-I) (-I))
  (six 1 (-I) I (-1) (I*c) (-I*c))
  (six 1 (-I*conj c) (-I) (I*conj c) (-1) I)
  (six 1 (I*conj c) (-I) (-I*conj c) I (-1))

variable {K : Type} [Field K]

/-- Solutions of the phase equations vanishing on both origin axes. -/
@[expose] def velocities (σ : K →+* ℂ) (c : ℂ) : Set (Matrix Site Site K) :=
  { X | (∀ i t : Site, i ≠ t →
      (∑ j ∈ positions, board c i j * conj (board c t j) * (σ (X i j) - σ (X t j))) = 0) ∧
    (∀ j : Site, X o j = 0) ∧ (∀ i : Site, X i o = 0) }

/-- Dephased dimension over the coefficient field embedded by `σ`. -/
@[expose] def defect (σ : K →+* ℂ) (c : ℂ) : ℕ :=
  Module.finrank K ↥(Submodule.span K (velocities σ c))

/-- Proposition 6 gives real defect four on the circle and rational defects at torsion phases. -/
@[expose] def statement : Prop :=
  ∀ c : ℂ, ‖c‖ = 1 →
    defect ofRealHom c = 4 ∧
    ((∃ n : ℕ, 0 < n ∧ c^n = 1) →
      defect (Rat.castHom ℂ) c = if c^4 = 1 then 4 else 1)

end BHP6.Dita
