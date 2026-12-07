/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Statements.Counting
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Statements of Lemmas 4.2 and 4.3, Theorem 4.4 at power heights and Remark 4.5

The objects of the proof of Theorem 4.4 in Section 4.2 and one `Prop` for each formalized
result:

* `GoodExtensionCount`: Lemma 4.2, for a good `k × n` partial Hadamard matrix (`IsGood`:
  conditions (I1) and (I2) on the net sum `netSum` and the phase sum `phaseSum`) with
  first row `1_n`, its extensions (`extensionWords`, `extensionCount`) and the averages
  over them (`extensionAverage`).
* `StoppedProcessSurvival`: Lemma 4.3, for the row process `rowProcess` stopped at the
  first matrix that is not good: every matrix from which it continues has an extension,
  and the mass it loses up to height `t` is at most `1/2`.
* `EntropyTendstoOneOfPowerHeight`: Theorem 4.4(2) at heights `t ≤ n^(1-δ)`.
* `DavisExpansionNormalized` and `DavisUniformNormalized`: Remark 4.5, Davis's theorems
  for `H(t, n)` in his normalization (`DavisExpansion`, `DavisUniform`) after the change
  of normalization to the `t × n` matrices of Section 4.2.

A stopped process is its continuation predicate and its jump weights.
-/

public section

namespace HadamardCount.PartialHadamard

section
open scoped BigOperators

/-- The squared Euclidean norm `‖v‖²`: the sum of the squares of the coordinates of `v`. -/
@[expose]
noncomputable def squaredNorm {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  ∑ j, (v j) ^ 2

/-- The phase `c_j · φ = ∑ᵢ A i j φ i` of column `j` of `A` at the point `φ`. -/
@[expose]
noncomputable def columnPhase {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℤ) (φ : Fin k → ℝ) (j : Fin n) : ℝ :=
  ∑ i, (A i j : ℝ) * φ i

end

/-- The first row of `A` is the all-ones vector `1_n`. -/
@[expose]
def firstRowOnes {t n : ℕ} (ht : 0 < t) (A : Matrix (Fin t) (Fin n) ℤ) : Prop :=
  ∀ j, A ⟨0, ht⟩ j = 1

/-- The extensions of `A`: the sign vectors, as Boolean words, orthogonal to every row of
`A`. -/
@[expose]
def extensionWords {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℤ) :
    Finset (Fin n → Bool) :=
  Finset.univ.filter (fun x => ∀ i : Fin k, ∑ j : Fin n, A i j * extensionSign (x j) = 0)

/-- `ext(A)`, the number of sign vectors orthogonal to every row of `A`. -/
@[expose]
def extensionCount {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℤ) : ℕ :=
  (extensionWords A).card

/-- The sum over the finite set divided by its cardinality. -/
@[expose]
noncomputable def uniformAverage {α : Type*} (S : Finset α) (f : α → ℝ) : ℝ :=
  (∑ x ∈ S, f x) / (S.card : ℝ)

/-- If the extension set `{±1}^n ∩ ker A` is nonempty, this is the uniform expectation of
`f` on it. The average is zero on the empty set. -/
@[expose]
noncomputable def extensionAverage {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℤ)
    (f : (Fin n → Bool) → ℝ) : ℝ := uniformAverage (extensionWords A) f

/-- The inner product `x · v` of a sign vector, given as a Boolean word, with `v`. -/
@[expose]
noncomputable def extensionDot {n : ℕ} (x : Fin n → Bool) (v : Fin n → ℝ) : ℝ :=
  ∑ j, (extensionSign (x j) : ℝ) * v j

section
open scoped BigOperators

/-- The squared Euclidean distance `‖u - v‖²`. -/
@[expose]
noncomputable def squaredDistance {n : ℕ} (u v : Fin n → ℝ) : ℝ :=
  ∑ j, (u j - v j)^2

/-- The inner product `x^(i) · v` of row `i` of `A` with `v`. -/
@[expose]
noncomputable def rowDot {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℤ) (i : Fin k)
    (v : Fin n → ℝ) : ℝ :=
  ∑ j, (A i j : ℝ) * v j

/-- The Voronoi cell `𝓕_k` of the period lattice `(π/2) · {m ∈ ℤ^k : ∑_a m_a even}`: the
points `φ` to which no point of the lattice is closer than `0`. -/
@[expose]
def voronoiCell (k : ℕ) : Set (Fin k → ℝ) :=
  {φ | ∀ m : Fin k → ℤ, Even (∑ i, m i) →
    squaredNorm φ ≤ squaredNorm (fun i => φ i - (Real.pi / 2) * (m i : ℝ))}

/-- The phase sum `Ψ_k(φ) = ∑_j sin²(c_j · φ)` of condition (I2). -/
@[expose]
noncomputable def phaseSum {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℤ) (φ : Fin k → ℝ) : ℝ :=
  ∑ j, (Real.sin (columnPhase A φ j))^2

/-- `S_max = ⌊(16/π²) · 1200² · t log n⌋`, the largest support size in the net sum. -/
@[expose]
noncomputable def maxSupportSize (n t : ℕ) : ℕ :=
  ⌊(16 / Real.pi^2) * (1200 : ℝ)^2 * (t : ℝ) * Real.log (n : ℝ)⌋₊

/-- Unit directions in the coordinate subspace supported on `S`. -/
@[expose]
def supportedUnit {n : ℕ} (S : Finset (Fin n)) (w : Fin n → ℝ) : Prop :=
  squaredNorm w = 1 ∧ ∀ j ∉ S, w j = 0

/-- The nets `𝒩_S` of Section 4.2: for each set `S` of columns, a set of at most `5^|S|` unit
vectors supported on `S`, at distance at least `1/2` from each other. When
`1 ≤ |S| ≤ S_max` they cover the unit vectors supported on `S` within distance `1/2`. -/
structure SupportedNets (n t : ℕ) where
  /-- Finite net of unit vectors supported on each column subset `S`. -/
  points : Finset (Fin n) → Finset (Fin n → ℝ)
  unit : ∀ S : Finset (Fin n), ∀ w ∈ points S, supportedUnit S w
  separated : ∀ S : Finset (Fin n), ∀ u ∈ points S, ∀ v ∈ points S,
    u ≠ v → (1 / 4 : ℝ) ≤ squaredDistance u v
  covering : ∀ S : Finset (Fin n), 1 ≤ S.card → S.card ≤ maxSupportSize n t →
    ∀ w : Fin n → ℝ, supportedUnit S w →
      ∃ v ∈ points S, squaredDistance w v ≤ (1 / 4 : ℝ)
  card_le : ∀ S : Finset (Fin n), (points S).card ≤ 5 ^ S.card

/-- The constant `β = 1/100` of the net sum. -/
@[expose]
noncomputable def beta : ℝ := 1 / 100

/-- The constant `κ = 0.001` of condition (I2). -/
@[expose]
noncomputable def kappa : ℝ := 1 / 1000

/-- The bound `e^(C₄β) = 2.2` of Lemma 4.2(2). -/
@[expose]
noncomputable def netSumGrowth : ℝ := 11 / 5

/-- The supports `S ⊆ [n]` with `1 ≤ |S| ≤ S_max` of the net sum. -/
@[expose]
noncomputable def netSumSupports (n t : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin n)).powerset.filter
    (fun S => 1 ≤ S.card ∧ S.card ≤ maxSupportSize n t)

/-- The weight `1 / (S_max 5^s binom(n, s))` of a net vector on a support of size `s` in the net
sum. -/
@[expose]
noncomputable def netSumWeight (n t : ℕ) (s : ℕ) : ℝ :=
  (1 / (maxSupportSize n t : ℝ)) * (1 / ((5 : ℝ)^s * (n.choose s : ℝ)))

/-- `∑_{i ≥ 2} (x^(i) · v)²`, the sum over every row of `A` except the first row.
In the normalized setting that row is `1_n`. -/
@[expose]
noncomputable def netSumScore {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℤ)
    (v : Fin n → ℝ) : ℝ :=
  ∑ i : Fin k, if i.val = 0 then 0 else (rowDot A i v)^2

/-- The net sum of a matrix with at least two rows: the weighted sum of
`exp(β ∑_{i ≥ 2} (x^(i) · v)²)` over the supports `S` and the net vectors `v ∈ 𝒩_S`. -/
@[expose]
noncomputable def netSumAtDepth {k n t : ℕ} (nets : SupportedNets n t)
    (A : Matrix (Fin k) (Fin n) ℤ) : ℝ :=
  ∑ S ∈ netSumSupports n t, ∑ v ∈ nets.points S,
    netSumWeight n t S.card * Real.exp (beta * netSumScore A v)

/-- The net sum `𝓔(A)` of Section 4.2: `1` for a matrix with one row, and `netSumAtDepth`
otherwise. -/
@[expose]
noncomputable def netSum {k n t : ℕ} (nets : SupportedNets n t)
    (A : Matrix (Fin k) (Fin n) ℤ) : ℝ :=
  if k = 1 then 1 else netSumAtDepth nets A

/-- Condition (I1): `𝓔(A) ≤ exp((log 2.2 + 1) max(t, 10))`. -/
@[expose]
def NetSumLe {k n t : ℕ} (nets : SupportedNets n t)
    (A : Matrix (Fin k) (Fin n) ℤ) : Prop :=
  netSum nets A ≤
    Real.exp ((Real.log netSumGrowth + 1) * (max t 10 : ℝ))

/-- Condition (I2): `Ψ_k(φ) ≥ κ n min(‖φ‖², 1)` for every `φ` in the Voronoi cell `𝓕_k`. -/
@[expose]
def PhaseSumGe {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℤ) : Prop :=
  ∀ φ ∈ voronoiCell k,
    kappa * (n : ℝ) * min (squaredNorm φ) 1 ≤ phaseSum A φ

/-- `A` is good: it satisfies (I1) and (I2). -/
@[expose]
def IsGood {k n t : ℕ} (nets : SupportedNets n t)
    (A : Matrix (Fin k) (Fin n) ℤ) : Prop :=
  NetSumLe nets A ∧ PhaseSumGe A

end

/-- The constant `c_* = 10^(-19)` of the height range `t ≤ c_* n / log n` of Lemmas 4.2 and
4.3. -/
@[expose]
noncomputable def cStar : ℝ := 1 / 10^19

/-- A sequence of `k` elements of `α`. -/
abbrev Path (α : Type*) (k : ℕ) := Fin k → α

/-- The weight `a` when `P` holds, and zero otherwise. -/
@[expose]
noncomputable def restrict (P : Prop) (a : ℝ) : ℝ :=
  @ite ℝ P (Classical.propDecidable P) a 0

/-- A stopped process on sequences of elements of `α`, with a continuation predicate
`alive k p` and real jump weights `jump k p x` for appending `x` to `p`. The weights
describe probabilities when they are nonnegative and sum to `1` at continuing sequences
and to `0` at stopped sequences. -/
structure StoppedProcess (α : Type*) [Fintype α] where
  /-- Continuation predicate specifying whether the process steps past a sequence `p`. -/
  alive : (k : ℕ) → Path α k → Prop
  /-- Real weight assigned to appending `x` to a sequence `p` of length `k`. -/
  jump : (k : ℕ) → Path α k → α → ℝ

section
variable {α : Type*} [Fintype α]

/-- The product of the jump weights along `p`, starting at `1` for the empty sequence. -/
@[expose]
noncomputable def mass (K : StoppedProcess α) : (k : ℕ) → Path α k → ℝ
  | 0, _ => 1
  | k + 1, p => mass K k (Fin.init p) * K.jump k (Fin.init p) (p (Fin.last k))

/-- The mass at height `k` on the sequences where the process stops. -/
@[expose]
noncomputable def lost (K : StoppedProcess α) (k : ℕ) : ℝ :=
  ∑ p, restrict (¬ K.alive k p) (mass K k p)

/-- A continuation predicate and a finite set of choices at each sequence. If the choices
at a continuing sequence are nonempty, `uniformJump` gives the uniform distribution on them.
An empty choice set gives zero weight to every jump. -/
structure UniformRowProcess (α : Type*) where
  /-- Continuation predicate specifying whether the process steps past a sequence `p`. -/
  alive : ∀ k : ℕ, Path α k → Prop
  /-- Finite set of allowed next elements from a sequence `p` of length `k`. -/
  choices : ∀ k : ℕ, Path α k → Finset α

/-- The jump weight of a uniform process: `1 / |choices|` on the choices at a sequence from
which it continues, and `0` otherwise. -/
@[expose]
noncomputable def uniformJump (U : UniformRowProcess α) (k : ℕ)
    (p : Path α k) (x : α) : ℝ :=
  restrict (U.alive k p ∧ x ∈ U.choices k p) (1 / ((U.choices k p).card : ℝ))

/-- The uniform process as a stopped process. -/
@[expose]
noncomputable def UniformRowProcess.stopped (U : UniformRowProcess α) : StoppedProcess α :=
  ⟨U.alive, uniformJump U⟩

end

/-- A sign row of length `n`, as a Boolean word. -/
abbrev Row (n : ℕ) := Fin n → Bool

section
open Matrix
open scoped BigOperators

/-- The row `1_n`. -/
@[expose]
def onesRow (n : ℕ) : Row n := fun _ => true

/-- The rows of `p` form a `k × n` partial Hadamard matrix with first row `1_n`. -/
@[expose]
def processValid {n : ℕ} (k : ℕ) (p : Path (Row n) k) : Prop :=
  IsPartialHadamard k n (matrixOfWords p) ∧
    ∀ h : 0 < k, firstRowOnes h (matrixOfWords p)

/-- The process continues from `p`: always at height `0`, and at height `1 ≤ k ≤ t` when the
rows of `p` form a partial Hadamard matrix with first row `1_n` that is good. It stops by
height `t + 1`. -/
@[expose]
def processContinues {n t : ℕ} (nets : SupportedNets n t) (k : ℕ)
    (p : Path (Row n) k) : Prop :=
  k = 0 ∨ (k ≤ t ∧ processValid k p ∧ IsGood nets (matrixOfWords p))

/-- The rows the process may add to `p`: `1_n` at height `0`, and afterwards the sign vectors
orthogonal to every row of `p`. -/
@[expose]
def processChoices {n : ℕ} (k : ℕ) (p : Path (Row n) k) : Finset (Row n) :=
  if k = 0 then {onesRow n} else extensionWords (matrixOfWords p)

/-- The row process of Section 4.2 starts with `1_n`. It continues from good partial
Hadamard matrices with first row `1_n` and height at most `t`. The choices are the sign
vectors orthogonal to every row. Lemma 4.3 guarantees a nonempty choice set at every
continuing state under its hypotheses. -/
@[expose]
noncomputable def rowProcess {n t : ℕ} (nets : SupportedNets n t) : UniformRowProcess (Row n) where
  alive := processContinues nets
  choices := processChoices

end

/-- Davis's reference count `2^(tn + 2·binom(t,2) - t + 1) (2πn)^(-binom(t,2)/2)` for `t`
rows and `n` columns. -/
@[expose]
noncomputable def davisReferenceCount (t n : ℕ) : ℝ :=
  (2 : ℝ) ^ (t * n + 2 * t.choose 2 - t + 1) *
    (2 * Real.pi * (n : ℝ)) ^ (-((t.choose 2 : ℕ) : ℝ) / 2)

/-- `A_{t,n} = 2^(tn - (t - 1)) (8/(πn))^(t(t - 1)/4)` of Remark 4.5. -/
@[expose]
noncomputable def partialHadamardApproximation (t n : ℕ) : ℝ :=
  (2 : ℝ) ^ (t * n - (t - 1)) *
    (8 / (Real.pi * (n : ℝ))) ^ ((t : ℝ) * ((t : ℝ) - 1) / 4)

/-- The error term `t²/s + t^(5/2)/s^(3/2) + t⁶/s² + e^(-ct²)` of Davis's Theorem 1.1, in his
parameter `s`, for matrices with `4s` columns. Remark 4.5 writes it with the number `n` of
columns in place of `s`. -/
@[expose]
noncomputable def davisError (c : ℝ) (t s : ℕ) : ℝ :=
  (t : ℝ)^2 / s + (t : ℝ)^((5 : ℝ)/2) / (s : ℝ)^((3 : ℝ)/2) +
    (t : ℝ)^6 / (s : ℝ)^2 + Real.exp (-c * (t : ℝ)^2)

/-- Davis's Theorem 1.1 [Davis 2026, arXiv:2603.30013v1] as a property of a count `H`: there
are `K, c_D, C > 0` and `t₀ ≥ 2` such that for `t ≥ t₀` and `s ≥ K t³`,
`|H(t, 4s) / R(t, 4s) - (1 - binom(t,3)/(8s))| ≤ C · (error term with c_D)`, where `R` is his
reference count. -/
@[expose]
def DavisExpansion (H : ℕ → ℕ → ℕ) : Prop :=
  ∃ (K c_D C : ℝ) (t₀ : ℕ), 0 < K ∧ 0 < c_D ∧ 0 < C ∧ 2 ≤ t₀ ∧
    ∀ t s : ℕ, t₀ ≤ t → 1 ≤ s → K * (t : ℝ)^3 ≤ (s : ℝ) →
      |(H t (4*s) : ℝ) / davisReferenceCount t (4*s) -
          (1 - (t.choose 3 : ℝ) / (8 * (s : ℝ)))| ≤
        C * davisError c_D t s

/-- The expansion of Remark 4.5 for `t × n` matrices: for `t ≥ t₀`, `4 ∣ n` and
`n ≥ C_D t³`,
`|H(t, n) / A_{t,n} - (1 - binom(t,3)/(2n))| ≤ C · (the error term at n, with c_D)`. -/
@[expose]
def DavisExpansionInColumns (H : ℕ → ℕ → ℕ) : Prop :=
  ∃ (C_D c_D C : ℝ) (t₀ : ℕ), 0 < C_D ∧ 0 < c_D ∧ 0 < C ∧ 2 ≤ t₀ ∧
    ∀ t n : ℕ, t₀ ≤ t → 1 ≤ n → 4 ∣ n → C_D * (t : ℝ)^3 ≤ (n : ℝ) →
      |(H t n : ℝ) / partialHadamardApproximation t n -
          (1 - (t.choose 3 : ℝ) / (2 * (n : ℝ)))| ≤
        C * davisError c_D t n

/-- Davis's Corollary 4.1 as a property of a count `H`: for every `ε > 0` there is `K > 0` with
`|H(t, 4s) / R(t, 4s) - 1| < ε` whenever `t ≥ 2` and `s ≥ K t³`. -/
@[expose]
def DavisUniform (H : ℕ → ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
    ∀ t s : ℕ, 2 ≤ t → 1 ≤ s → K * (t : ℝ)^3 ≤ (s : ℝ) →
      |(H t (4*s) : ℝ) / davisReferenceCount t (4*s) - 1| < ε

/-- The same uniform asymptotic for `t × n` matrices: for every `ε > 0` there is `K > 0` with
`|H(t, n) / A_{t,n} - 1| < ε` whenever `t ≥ 2`, `4 ∣ n` and `n ≥ K t³`. -/
@[expose]
def DavisUniformInColumns (H : ℕ → ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
    ∀ t n : ℕ, 2 ≤ t → 1 ≤ n → 4 ∣ n → K * (t : ℝ)^3 ≤ (n : ℝ) →
      |(H t n : ℝ) / partialHadamardApproximation t n - 1| < ε

/-! ## The statements -/

section
open Filter MeasureTheory
open scoped BigOperators Topology

/-- Lemma 4.2. Let `n ≥ n₁ = 10^32` with `4 ∣ n`, let `1 ≤ k ≤ t ≤ c_* n / log n` with
`c_* = 10^(-19)` (`cStar`), and let `A` be a
good `k × n` partial Hadamard matrix with first row `1_n`. Then
(1) `ext(A) ≥ (6/25) 2^n (8/(πn))^(k/2) e^(-k²/(2n))`; and
(2) a uniform sign vector `x` orthogonal to every row of `A` has
`E[e^(x·v)] ≤ 3 e^(‖v‖²)` for `‖v‖_∞ ≤ 1`, and `E[e^((x·w)²/100)] ≤ 11/5` for every unit
vector `w` supported on a set `S` of columns. -/
@[expose]
def GoodExtensionCount : Prop :=
  ∀ {k n t : ℕ} (A : Matrix (Fin k) (Fin n) ℤ),
    10^32≤n → ∀ (hk : 0<k), k≤t → 4∣n →
    (t:ℝ)≤cStar*(n:ℝ)/Real.log (n:ℝ) →
    IsPartialHadamard k n A → firstRowOnes hk A →
    ∀ (nets : SupportedNets n t), IsGood nets A →
    ((6/25:ℝ)*(2:ℝ)^n*(8/(Real.pi*(n:ℝ)))^((k:ℝ)/2) *
      Real.exp (-(1/2:ℝ)*(k:ℝ)^2/(n:ℝ)) ≤ (extensionCount A:ℝ)) ∧
    (∀ v : Fin n → ℝ, (∀ j, |v j|≤1) →
      extensionAverage A (fun x => Real.exp (extensionDot x v))≤3*Real.exp
        (squaredNorm v)) ∧
    (∀ (S : Finset (Fin n)) (w : Fin n → ℝ), supportedUnit S w →
      extensionAverage A (fun x => Real.exp ((1/100:ℝ)*(extensionDot x w)^2))≤11/5)

/-- Lemma 4.3. Let `n ≥ n₁ = 10^32` with `4 ∣ n` and `1 ≤ t ≤ c_* n / log n`, where
`c_* = 10^(-19)`. Start from the row `1_n` and add rows uniformly among the sign vectors
orthogonal to every row, stopping at the first matrix that is not good (`rowProcess`). Every
matrix from which the process continues has such a vector, so the process is a probability
process, and the mass lost up to height `t` is at most `1/2`, that is, `P(τ ≤ t) ≤ 1/2`. -/
@[expose]
def StoppedProcessSurvival : Prop :=
  ∀ {n t : ℕ}, 10^32 ≤ n → 4 ∣ n → 1 ≤ t →
    (t : ℝ) ≤ cStar * (n : ℝ) / Real.log (n : ℝ) →
    ∀ nets : SupportedNets n t,
    (∀ (k : ℕ) (p : Path (Row n) k), (rowProcess nets).alive k p →
      ((rowProcess nets).choices k p).Nonempty) ∧
    (∑ k ∈ Finset.range (t+1), lost (rowProcess nets).stopped k) ≤ 1/2

end

section
open Filter
open scoped Topology

/-- Theorem 4.4(2) for `t ≤ n^(1-δ)`: along sequences with `n → ∞`, `4 ∣ n` and
`1 ≤ t ≤ n^(1-δ)` for a fixed `δ > 0`, the normalized entropy of `H(t, n)` tends to `1`. -/
@[expose]
def EntropyTendstoOneOfPowerHeight : Prop :=
  ∀ {n t : ℕ → ℕ}, Tendsto n atTop atTop → (∀ᶠ i in atTop, 4 ∣ n i) →
    (∀ᶠ i in atTop, 1 ≤ t i) → ∀ {δ : ℝ}, 0 < δ →
    (∀ᶠ i in atTop, (t i : ℝ) ≤ (n i : ℝ)^(1-δ)) →
    Tendsto (fun i => partialHadamardEntropy (t i) (n i)) atTop (𝓝 1)

end

/-- Remark 4.5: Davis's Theorem 1.1 for `H` gives the expansion of `H(t, n) / A_{t,n}` for
`t × n` matrices with `4 ∣ n`. -/
@[expose]
def DavisExpansionNormalized : Prop :=
  DavisExpansion partialHadamardCount → DavisExpansionInColumns partialHadamardCount

/-- Remark 4.5: Davis's Corollary 4.1 for `H` gives `H(t, n) / A_{t,n} → 1` uniformly in
`t ≥ 2` as `n / t³ → ∞`, for `t × n` matrices with `4 ∣ n`. -/
@[expose]
def DavisUniformNormalized : Prop :=
  DavisUniform partialHadamardCount → DavisUniformInColumns partialHadamardCount

end HadamardCount.PartialHadamard
