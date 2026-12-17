module

public import PolynomialSums

/-! The transfer from section tests to branching programs. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

/-- The dimension of the forms on the main input whose pullbacks belong to `A`. -/
@[expose] def pureRank (n m : ℕ) (A : Submodule F (V (n + m) →ₗ[F] F)) : ℕ :=
  Module.finrank F (A.comap (mainBits n m).dualMap)

/-- Agreement on the suffix queries at `i` preserves their span and the output.
The strong model uses one span for all inputs. -/
@[expose] def StableSuffix {N : ℕ} (mode : Bool) (A : Submodule F (V N →ₗ[F] F))
    (σ : V N → F) : Prop :=
  ∃ W : V N → Submodule F (V N →ₗ[F] F),
    (∀ i, Disjoint A (W i)) ∧
    (∀ i j, j - i ∈ (W i).dualCoannihilator → W j = W i ∧ σ j = σ i) ∧
    (mode = true → ∀ i j, W i = W j)

/-- At a reachable vertex of a weak program, the suffix is stable on all inputs,
including those that bypass the vertex when run from the root. -/
@[expose] def WeakCutSuffix : Prop :=
  ∀ N s : ℕ, ∀ P : Program N s, P.IsWeak → ∀ v, P.Reachable v →
    ∀ A ≤ P.strictPast v, StableSuffix false A (fun i => P.runFrom i (.inl v))

/-- The answers on `A` determine membership in `M`. The suffix agrees with the program on `M`
and has a value on every input. -/
@[expose] def IsCutPart (mode : Bool) (n m a : ℕ) (M : Finset (V (n + m)))
    (out : V (n + m) → F) : Prop :=
  ∃ (A : Submodule F (V (n + m) →ₗ[F] F)) (σ : V (n + m) → F),
    pureRank n m A = a ∧ StableSuffix mode A σ ∧
    (∀ i ∈ M, ∀ j, j - i ∈ A.dualCoannihilator → j ∈ M) ∧
    (∀ i ∈ M, out i = σ i)

/-- One part per labeled branch, with one extra index for a root sink. -/
@[expose] def CutPartition : Prop :=
  ∀ n m s a : ℕ, 1 ≤ a → a ≤ n → ∀ (mode : Bool) (P : Program (n + m) s),
    (if mode then P.IsStrong else P.IsWeak) →
    ∃ M : Option (Fin s × F) → Finset (V (n + m)),
      (∀ u : V (n + m) → ℝ, ∑ e, ∑ i ∈ M e, u i = ∑ i, u i) ∧
      ∀ e, (M e).Nonempty → IsCutPart mode n m a (M e) P.run

/-- The answers `L i = (x,z)` determine the first main coordinates.
Every answer pair allows every value of the remaining coordinates `Y i`. -/
@[expose] def CutCoordinates : Prop :=
  ∀ n m a t : ℕ, a + t = n → ∀ A : Submodule F (V (n + m) →ₗ[F] F),
    pureRank n m A = a →
    ∃ (r : ℕ) (T : (V a × V t) ≃ₗ[F] V n)
      (L : V (n + m) →ₗ[F] V a × V r) (Y : V (n + m) →ₗ[F] V t),
      L.ker = A.dualCoannihilator ∧ Function.Surjective (L.prod Y) ∧
      ∀ i, mainBits n m i = T ((L i).1, Y i)

/-- Resampling the answers preserves the joint law of the answers, free coordinates,
and suffix output. The original full input indexes the affine maps for each fixed `z`. -/
@[expose] def CutTransport : Prop :=
  ∀ N a r t : ℕ, ∀ (mode : Bool) (A : Submodule F (V N →ₗ[F] F)) (σ : V N → F),
    StableSuffix mode A σ → ∀ (L : V N →ₗ[F] V a × V r) (Y : V N →ₗ[F] V t),
    L.ker = A.dualCoannihilator → Function.Surjective (L.prod Y) →
    ∃ g : V r → V N → V a →ᵃ[F] V t,
      (∀ z, UniformRows (g z) ∧ (mode = true → ParallelRows (g z))) ∧
      ∀ u : V a × V r → V t → F → ℝ,
        uniformMean (fun i => u (L i) (Y i) (σ i)) =
          uniformMean fun p : V a × V r => uniformMean fun i => u p (g p.2 i p.1) (σ i)

/-- The main term scales with the size of the part. The exceptional rows together cost
at most `2 ^ (k + t + m)` full inputs. -/
@[expose] def CutPartBound : Prop :=
  ∀ n m a t k b : ℕ, a + t = n → ∀ (mode : Bool) (f : V n → F),
    SectionTest mode t k b f → ∀ (M : Finset (V (n + m))) (out : V (n + m) → F),
    IsCutPart mode n m a M out →
    |∑ i ∈ M, bitSign (f (mainBits n m i) + out i)| ≤
      1 / (2 : ℝ) ^ b * M.card + 2 ^ (k + t + m)

end PolynomialSums
