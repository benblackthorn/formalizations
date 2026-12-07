/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Statements of Section 2: lattice points of a weakly stable translate in a ball

The objects of Section 2 and one `Prop` for each formalized result:

* `WeaklyStable D L` is Definition 2.1, with the covolume of a sublattice taken in its
  real span (`covolumeInSpan`). `WeaklyStableGram D L` is the same
  property in Gram-determinant form (`WeaklyStableGramIffWeaklyStable`), and
  `WeaklyStableIffScaleInv` is the scaling of Definition 2.1.
* `ExistsPolynomialApproximation`: Lemma 2.2.
* `CardBallLeBinomial` and `LogCardBallLe`: the two assertions of Proposition 2.3, for a
  lattice spanned by a basis `b` of a subspace `V`, a translate `x + L` and a ball of
  centre `c` (`ambientTranslateBall`). Weak stability enters in its covolume form
  `CovolumeLowerBound`.
* `LogCardBallLeRate`: Corollary 2.4.
* `ExistsLogConcaveDensity`: the existence direction of Theorem 1.1 of Letwin, Reis and
  Rothvoss, which the proof of Proposition 2.3 cites, for a lattice whose dual is weakly
  stable (`DualWeaklyStable`).
-/

public section

section

noncomputable section
open scoped InnerProductSpace

namespace HadamardCount.LatticePoints

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Definition 2.1 in Gram-determinant form: `D > 0`, and every family of `k` vectors
of `L` with positive Gram determinant has Gram determinant at least `D^(2k)`. -/
@[expose]
def WeaklyStableGram (D : ℝ) (L : Submodule ℤ E) : Prop :=
  0 < D ∧ ∀ (k : ℕ) (u : Fin k → E), (∀ i, u i ∈ L) →
    0 < (Matrix.gram ℝ u).det → D ^ (2 * k) ≤ (Matrix.gram ℝ u).det

/-- The lattice `aL`, the image of `L` under multiplication by `a`. -/
@[expose]
def scaleLattice (a : ℝ) (L : Submodule ℤ E) : Submodule ℤ E :=
  L.map ((a • (LinearMap.id : E →ₗ[ℝ] E)).restrictScalars ℤ)

end HadamardCount.LatticePoints
end
end

section

noncomputable section
open Set Module MeasureTheory
open scoped InnerProductSpace BigOperators
namespace HadamardCount.LatticePoints
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Every family of vectors with integer inner products against `L` and positive Gram
determinant has Gram determinant at least one. For a lattice of full rank, this says that
its dual lattice is weakly stable. -/
@[expose]
def DualWeaklyStable (L:Submodule ℤ E) : Prop :=
  ∀(k:ℕ) (u:Fin k→E), (∀ i (z:E), z∈L → ∃m:ℤ, ⟪u i,z⟫_ℝ=(m:ℝ)) →
    0 < (Matrix.gram ℝ u).det → 1 ≤ (Matrix.gram ℝ u).det

end HadamardCount.LatticePoints
end
end

section

noncomputable section
open Set Module MeasureTheory
open scoped InnerProductSpace BigOperators
namespace HadamardCount.LatticePoints
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The volume, in `V`, of the fundamental parallelepiped of a basis `b` of `V`. -/
@[expose]
def subspaceCovolume (V:Submodule ℝ E) {k:ℕ} (b:Basis (Fin k) ℝ V) : ℝ :=
  letI : MeasurableSpace V:=borel _
  haveI : BorelSpace V:=⟨rfl⟩
  volume.real (ZSpan.fundamentalDomain b)

/-- For every subspace `V` and every basis `b` of `V` made of `k` vectors of `L`, the lattice
spanned by `b` has covolume at least `D^k` in `V`. Together with `D > 0` this is equivalent
to `WeaklyStableGram D L` (`weaklyStableGram_iff_covolumeLowerBound`). -/
@[expose]
def CovolumeLowerBound (L:Submodule ℤ E) (D:ℝ) : Prop :=
  ∀(V:Submodule ℝ E)(k:ℕ)(b:Basis (Fin k) ℝ V),
    (∀i,((b i : V):E)∈L) → D^k ≤ subspaceCovolume V b

end HadamardCount.LatticePoints
end
end

section

noncomputable section
open Module MeasureTheory

namespace HadamardCount.LatticePoints

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The covolume of `Y` in the subspace `V`, for the volume of `V` with its Borel
structure. When `Y` has full rank in `V`, this is the covolume of Definition 2.1. -/
@[expose]
def covolumeInSpan (V : Submodule ℝ E) (Y : Submodule ℤ V) : ℝ :=
  letI : MeasurableSpace V := borel _
  haveI : BorelSpace V := ⟨rfl⟩
  ZLattice.covolume Y volume

/-- Definition 2.1: `D > 0`, and every discrete sublattice `Y` of `L` of positive rank,
of full rank in its real span `V`, satisfies `covol(Y)^(1/rank Y) ≥ D`, with the
covolume taken in `V`. -/
@[expose]
def WeaklyStable (D : ℝ) (L : Submodule ℤ E) : Prop :=
  0 < D ∧ ∀ (V : Submodule ℝ E) (Y : Submodule ℤ V) [DiscreteTopology Y] [IsZLattice ℝ Y],
    0 < finrank ℤ Y → (∀ y : Y, ((y : V) : E) ∈ L) →
    D ≤ covolumeInSpan V Y ^ (finrank ℤ Y : ℝ)⁻¹

end HadamardCount.LatticePoints
end
end

section

noncomputable section

namespace HadamardCount.LatticePoints

/-- The constant `1 + (8πe + 12)A²` of (2.1) and Corollary 2.4. -/
@[expose]
def ballCountConstant (A : ℝ) : ℝ :=
  1 + (8 * Real.pi * Real.exp 1 + 12) * A^2

/-- The degree `⌈4πe r²⌉` of the first assertion of Proposition 2.3. -/
@[expose]
def ballCountDegree (r : ℝ) : ℕ :=
  ⌈4 * Real.pi * Real.exp 1 * r^2⌉₊

end HadamardCount.LatticePoints
end
end

section

noncomputable section
open Set Module MeasureTheory
open scoped InnerProductSpace
namespace HadamardCount.LatticePoints
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {k:ℕ}

/-- The points of the translate `x + L`, for a lattice `L` in the subspace `V`, in the
closed ball of centre `c` and radius `r`. -/
@[expose]
def ambientTranslateBall (V:Submodule ℝ E) (L:Submodule ℤ V) (x c:E) (r:ℝ) : Set E :=
  ((fun v:V=>x+(v:E)) '' (L:Set V)) ∩ Metric.closedBall c r

end HadamardCount.LatticePoints
end
end

section

noncomputable section
open Module MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal InnerProductSpace

namespace HadamardCount.LatticePoints
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {n : ℕ}

/-- The lattice of integer combinations of the basis `b`, as a subgroup of `E`. -/
abbrev basisLattice (b : Basis (Fin n) ℝ E) : AddSubgroup E :=
  (Submodule.span ℤ (Set.range b)).toAddSubgroup

end HadamardCount.LatticePoints
end
end

section

noncomputable section
open Module MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal InnerProductSpace
namespace HadamardCount.LatticePoints.Density

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The measure with density `f` with respect to volume. -/
@[expose]
def densityMeasure (f : E → ℝ) : Measure E :=
  volume.withDensity (fun x => ENNReal.ofReal (f x))

end HadamardCount.LatticePoints.Density
end
end

/-! ## The statements -/

section

noncomputable section
open Module MeasureTheory

namespace HadamardCount.LatticePoints

/-- Definition 2.1 is equivalent to its Gram-determinant form. -/
@[expose]
def WeaklyStableGramIffWeaklyStable : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (D : ℝ) (L : Submodule ℤ E), WeaklyStableGram D L ↔ WeaklyStable D L

/-- The scaling in Definition 2.1: for `D > 0`, `L` is `D`-weakly stable if and only if
`D⁻¹L` is weakly stable. -/
@[expose]
def WeaklyStableIffScaleInv : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {D : ℝ}, 0 < D → ∀ (L : Submodule ℤ E),
    WeaklyStable D L ↔ WeaklyStable 1 (scaleLattice D⁻¹ L)

end HadamardCount.LatticePoints
end
end

section

noncomputable section
open MeasureTheory

namespace HadamardCount.LatticePoints

universe u

/-- Lemma 2.2. For `v > 0` and `ℓ ≥ 1`, one polynomial `P` of degree at most `ℓ - 1` serves
every real random variable `X` on a probability space whose exponential moments are
integrable and satisfy `E[e^{uX}] ≤ e^{vu²/2}`: the squared error `|e^{iX} - P(X)|²` is
integrable, and its mean is at most `e^{v(ρ-1)} ρ^{-ℓ} / (1 - ρ^{-1})` for every `ρ > 1`. -/
@[expose]
def ExistsPolynomialApproximation : Prop :=
  ∀ (v : ℝ), 0 < v → ∀ (ℓ : ℕ), 1 ≤ ℓ →
    ∃ P : Polynomial ℂ, P.natDegree ≤ ℓ - 1 ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (X : Ω → ℝ), Measurable X →
        (∀ u : ℝ, Integrable (fun ω => Real.exp (u * X ω)) μ ∧
          (∫ ω, Real.exp (u * X ω) ∂μ) ≤ Real.exp (v * u ^ 2 / 2)) →
        Integrable
          (fun ω => ‖Complex.exp ((X ω : ℂ) * Complex.I) - P.eval (X ω : ℂ)‖ ^ 2) μ ∧
        ∀ ρ : ℝ, 1 < ρ →
          (∫ ω, ‖Complex.exp ((X ω : ℂ) * Complex.I) - P.eval (X ω : ℂ)‖ ^ 2 ∂μ) ≤
            Real.exp (v * (ρ - 1)) * ρ⁻¹ ^ ℓ / (1 - ρ⁻¹)

end HadamardCount.LatticePoints
end
end

section

noncomputable section

open MeasureTheory Module
open scoped ENNReal InnerProductSpace

namespace HadamardCount.LatticePoints

/-- Proposition 2.3, first assertion. Let `L` be a weakly stable lattice of rank `k`
spanning the subspace `V`. Every closed ball of radius `r` contains at most
`2 binom(k + d, d)` points of the translate `x + L`, where `d = ⌈4πe r²⌉`. -/
@[expose]
def CardBallLeBinomial : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {k : ℕ} (V : Submodule ℝ E) (b : Basis (Fin k) ℝ V),
    CovolumeLowerBound (Submodule.span ℤ (Set.range b)) 1 →
    ∀ (x c : E) (r : ℝ),
    let d := ballCountDegree r
    (ambientTranslateBall V (Submodule.span ℤ (Set.range b)) x c r).ncard ≤
      2 * (k+d).choose d

/-- Proposition 2.3, second assertion. Let `h ≥ 1`, `D ≥ 1` and `N ≥ 0`, and let `L` be
a `D`-weakly stable lattice of rank `k ≤ hN` spanning the subspace `V`. A closed ball of
radius `r ≤ A√N` contains `M` points of `x + L`, where
`log max(1, M) ≤ (1 + (8πe + 12)A²)(N/D²) log(3hD²)`, the bound (2.1). -/
@[expose]
def LogCardBallLe : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {k : ℕ} (V : Submodule ℝ E) (b : Basis (Fin k) ℝ V) (x c : E)
    (A N D h r : ℝ), 0 ≤ N → 1 ≤ D → 1 ≤ h →
    CovolumeLowerBound (Submodule.span ℤ (Set.range b)) D →
    (k:ℝ) ≤ h*N → r ≤ A*Real.sqrt N →
    Real.log (max 1
      ((ambientTranslateBall V (Submodule.span ℤ (Set.range b)) x c r).ncard : ℝ)) ≤
      ballCountConstant A * (N / D^2) * Real.log (3*h*D^2)

/-- Corollary 2.4: under the hypotheses of `LogCardBallLe`,
`log max(1, M) ≤ (1 + (8πe + 12)A²)(N/D) log(3hD²)`. -/
@[expose]
def LogCardBallLeRate : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {k : ℕ} (V : Submodule ℝ E) (b : Basis (Fin k) ℝ V) (x c : E)
    (A N D h r : ℝ), 0 ≤ N → 1 ≤ D → 1 ≤ h →
    CovolumeLowerBound (Submodule.span ℤ (Set.range b)) D →
    (k:ℝ) ≤ h*N → r ≤ A*Real.sqrt N →
    Real.log (max 1
      ((ambientTranslateBall V (Submodule.span ℤ (Set.range b)) x c r).ncard : ℝ)) ≤
      ballCountConstant A * (N / D) * Real.log (3*h*D^2)

end HadamardCount.LatticePoints
end
end

section

noncomputable section
open Module MeasureTheory Set
open scoped ContDiff InnerProductSpace
namespace HadamardCount.LatticePoints.Density

/-- The existence direction of Theorem 1.1 of Letwin, Reis and Rothvoss. If the dual of
the lattice `L` spanned by the basis `b` is weakly stable, there is a positive smooth `f`
such that `densityMeasure f` is a probability measure invariant under `x ↦ -x`, the second
derivative of `-log f` is at least `(2π/e)‖v‖²` in every direction `v`, that is
`∇²(-log f) ⪰ (2π/e)I`, and `∑_{z ∈ L} f(z + x) = 1/covol(L)` for every `x`. -/
@[expose]
def ExistsLogConcaveDensity : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (b : Basis (Fin n) ℝ E),
    DualWeaklyStable (Submodule.span ℤ (Set.range b)) →
    ∃ f : E → ℝ, (∀ x, 0 < f x) ∧ ContDiff ℝ ∞ f ∧
      IsProbabilityMeasure (densityMeasure f) ∧
      Measure.map (fun x : E => -x) (densityMeasure f) = densityMeasure f ∧
      (∀ x v, (2*Real.pi/Real.exp 1)*‖v‖^2 ≤
        iteratedFDeriv ℝ 2 (fun y => -Real.log (f y)) x ![v,v]) ∧
      (∀ x, (∑' z : basisLattice b, f ((z:E)+x)) =
        (volume (ZSpan.fundamentalDomain b)).toReal⁻¹)

end HadamardCount.LatticePoints.Density
end
end
