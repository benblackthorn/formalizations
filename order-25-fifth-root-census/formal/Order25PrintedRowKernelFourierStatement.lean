module

public import Order25PrintedProjectiveRowsStatement
public import Order25LinesStatement
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.LinearMap.Defs

/-! State the relation between the projective row kernel and the Fourier case. -/

public section

noncomputable section
namespace LegendrePairs.Order25.FifthCensus.ProjectiveRows

open GapData (F phase)
open GapPair.Projected.FourierRigidity.TableProjective (Moves ProjectiveWord Word anchor wordClass)
open LegendrePairs.Order25.Lines (A Fourier)

/-- The published character table, with the original chart column order. -/
@[expose] def standardFourierSquare : Square := fun i j => phase (A Fourier i j)

/-- The projective words whose translations preserve the set of projective rows. -/
abbrev OriginalRowKernel (e : Axis → Word) := {q : ProjectiveWord // Moves e q}

/-- The row-kernel alternatives and comparison of nonzero translations on the original labels.
-/
@[expose] def originalRowKernelFourierClaim : Prop :=
  originalProjectiveRowsClaim ∧
  ∀ H : Square, butson H →
    ∀ e : Axis → Word, ReadsOriginal H e →
      (Nat.card (OriginalRowKernel e) = 1 ↔ ¬ ∃ q : ProjectiveWord, Moves e q ∧ q ≠ wordClass 0) ∧
      (Nat.card (OriginalRowKernel e) = 1 ∨ Nat.card (OriginalRowKernel e) = 5 ∨
        Nat.card (OriginalRowKernel e) = 25) ∧
      (Nat.card (OriginalRowKernel e) = 25 →
        ordinary standardFourierSquare H ∧
        (∃ P : Axis →ₗ[F] Word, Function.Injective P ∧
          ∀ v : Word, (∃ x : Axis, P x = v) ↔ v (0,0) = 0 ∧ Moves e (wordClass v)) ∧
        (∀ (i₀ : Axis) (w : Word),
          (∃ i : Axis, anchor (e i) = w) ↔
            ∃ v : Word, v (0,0) = 0 ∧ Moves e (wordClass v) ∧ w = anchor (e i₀) + v) ∧
        ∀ i₀ : Axis, ∃ R C : Equiv.Perm Axis,
          ∀ i j, (e i j - e i (0,0)) - (e i₀ j - e i₀ (0,0)) = A Fourier (R i) (C j)) ∧
      ((∃ q : ProjectiveWord, Moves e q ∧ q ≠ wordClass 0) →
        ¬ ordinary standardFourierSquare H → Nat.card (OriginalRowKernel e) = 5) ∧
      (Nat.card (OriginalRowKernel e) = 25 →
        ∀ (i₀ : Axis) (g h : Word), g (0,0) = 0 → h (0,0) = 0 →
          Moves e (wordClass g) → Moves e (wordClass h) → g ≠ 0 → h ≠ 0 →
          ∃ R C : Equiv.Perm Axis,
            (∀ j, h (C j) = g j) ∧
            ∀ i j, (e (R i) (C j) - e (R i) (0,0)) - (e i₀ (C j) - e i₀ (0,0)) =
              (e i j - e i (0,0)) - (e i₀ j - e i₀ (0,0)))

end LegendrePairs.Order25.FifthCensus.ProjectiveRows
end
