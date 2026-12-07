module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.NumberTheory.Cyclotomic.Gal

/-!
# Theorems 3.1, 3.3 and 3.4, Proposition 4.1 and Theorem 4.4

The statements compared for "An upper bound of exp(O(n²/log n)) on the number of Hadamard
matrices", version 1.1.0. The definitions and statements below repeat the library modules
`HadamardCount.Statements.Basic` and `HadamardCount.Statements.Counting` word for word, and
this module imports the Mathlib modules that they import. The last section states the six
compared theorems; the proof of each is the placeholder `sorry`, and the Solution proves
the same statement in the library.

Conventions: `log` is the natural logarithm and `logCount a = log max(1, a)`. Matrices are
labelled: two matrices that differ in an entry count separately. Only `H_eq(t, n)` counts
classes, modulo signed permutations of rows and columns.
-/

public section

namespace HadamardCount

/-- Integer matrices with `m` rows and `n` columns. -/
abbrev ZMat (m n : ℕ) := Matrix (Fin m) (Fin n) ℤ

/-- The Gram matrix `A Aᵀ` of the rows of `A`. -/
@[expose]
def rowGram {m n : ℕ} (A : ZMat m n) : ZMat m m := A * A.transpose

/-- The set `𝒜(G; t, n)` of realizations of `G`: the `t × n` integer matrices `A` with
`A Aᵀ = G`. -/
@[expose]
def realizations (t n : ℕ) (G : ZMat t t) : Set (ZMat t n) := {A | rowGram A = G}

/-- The number `|𝒜(G; t, n)|` of realizations of `G`. -/
@[expose]
noncomputable def realizationCount (t n : ℕ) (G : ZMat t t) : ℕ := (realizations t n G).ncard

/-- The quantity `log max(1, a)`. -/
@[expose]
noncomputable def logCount (a : ℕ) : ℝ := Real.log (max 1 (a : ℝ))

/-- The per-row cap: `G i i ≤ K² n` for every `i`. -/
@[expose]
def PerRowCap {t : ℕ} (n : ℕ) (G : ZMat t t) (K : ℝ) : Prop :=
  ∀ i, (G i i : ℝ) ≤ K^2 * (n : ℝ)

/-- The trace cap: `0 ≤ tr G ≤ K² n²`. -/
@[expose]
def TraceCap {t : ℕ} (n : ℕ) (G : ZMat t t) (K : ℝ) : Prop :=
  0 ≤ Matrix.trace G ∧ ((Matrix.trace G : ℤ) : ℝ) ≤ K^2*(n:ℝ)^2

/-- A `t × n` integer matrix is a sign matrix if every entry is `1` or `-1`. -/
@[expose]
def IsSignMatrix (t n : ℕ) (M : Matrix (Fin t) (Fin n) ℤ) : Prop :=
  ∀ i j, M i j = 1 ∨ M i j = -1

/-- The sign realizations of `G`: realizations whose entries are all `1` or `-1`. -/
@[expose]
def signRealizations (t n : ℕ) (G : ZMat t t) : Set (ZMat t n) :=
  {A | rowGram A = G ∧ IsSignMatrix t n A}

end HadamardCount

public section

/-! ## Hadamard matrices and Theorems 3.1 and 3.3 -/

namespace HadamardCount

open Matrix

/-- The number `H(n)` of labelled Hadamard matrices of order `n`: the `n × n` integer
matrices `H` with Mathlib's `Matrix.IsHadamard H`, that is, with entries `±1` and
`H Hᵀ = Hᵀ H = n I`. -/
@[expose]
noncomputable def hadamardCount (n : ℕ) : ℕ :=
  ({H : ZMat n n | Matrix.IsHadamard H} : Set (ZMat n n)).ncard

end HadamardCount

namespace HadamardCount.Counting

/-- Theorem 3.1: there is `C > 0` with `log max(1, H(n)) ≤ C n² / log(3n)` for `n ≥ 2`, and
for every `K ≥ 1` there is `C₂ > 0` (print's `C₂(K)`) with the bound `C₂ n² / log(3n)` on the
realizations of a symmetric `G` under the per-row cap, for `n ≥ 1` and `1 ≤ t ≤ n`. -/
@[expose]
def MultiscaleBound : Prop :=
  (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      logCount (HadamardCount.hadamardCount n) ≤ C*(n:ℝ)^2 / Real.log (3*(n:ℝ))) ∧
  (∀ K : ℝ, 1 ≤ K → ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ (n t : ℕ),
    1 ≤ n → 1 ≤ t → t ≤ n →
    ∀ G : ZMat t t, G.IsSymm → PerRowCap n G K →
      logCount (realizationCount t n G) ≤ C₂*(n:ℝ)^2 / Real.log (3*(n:ℝ)))

/-- Theorem 3.3. For every `K ≥ 1` there is `C₁ > 0` such that for `n ≥ 2`,
`1 ≤ t ≤ n` and every symmetric `G` under the trace cap `0 ≤ tr G ≤ K² n²`:
`log max(1, |𝒜(G; t, n)|) ≤ C₁ n² (log log(3 + n))² / log(3 + n)`; the sign
realizations of `G` obey
`log max(1, |𝒜(G; t, n) ∩ {±1}^(t × n)|) ≤ C₁ n² log log(3 + n) / log(3 + n)`;
and under the per-row cap the same bound holds for `log max(1, |𝒜(G; t, n)|)`. -/
@[expose]
def SingleScaleBound : Prop :=
  ∀ K : ℝ, 1 ≤ K →
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ (n t : ℕ), 2 ≤ n → 1 ≤ t → t ≤ n → ∀ G : ZMat t t, G.IsSymm → TraceCap n G K →
        logCount (realizationCount t n G) ≤ C₁*(n:ℝ)^2*(Real.log (Real.log (3+(n:ℝ))))^2 /
          Real.log (3+(n:ℝ)) ∧
        logCount (signRealizations t n G).ncard ≤ C₁*(n:ℝ)^2*Real.log (Real.log (3+(n:ℝ))) /
          Real.log (3+(n:ℝ)) ∧
        (PerRowCap n G K →
          logCount (realizationCount t n G) ≤ C₁*(n:ℝ)^2*Real.log (Real.log (3+(n:ℝ))) /
            Real.log (3+(n:ℝ)))

end HadamardCount.Counting

/-! ## Theorem 3.4 -/

section

open scoped BigOperators ComplexConjugate
noncomputable section
namespace HadamardCount.Counting.Cyclotomic

/-- The cyclotomic field `ℚ(ζ_q)`. -/
abbrev field (q : ℕ) := CyclotomicField q ℚ

/-- The ring `𝒪 = ℤ[ζ_q]`. -/
abbrev O (q : ℕ) := CyclotomicRing q ℤ ℚ

/-- The inclusion of `𝒪` in `ℚ(ζ_q)`. -/
abbrev inc (q : ℕ) := algebraMap (O q) (field q)

/-- The trace `Tr` from `ℚ(ζ_q)` to `ℚ`. -/
abbrev trace (q : ℕ) := Algebra.trace ℚ (field q)

variable (q : ℕ) [NeZero q]

/-- The complex matrix of `A` under the embedding `σ`, entry by entry. -/
@[expose]
def complexEntries {t n : ℕ} (σ : field q →ₐ[ℚ] ℂ) (A : Matrix (Fin t) (Fin n) (O q)) :
    Matrix (Fin t) (Fin n) ℂ := fun i j => σ (inc q (A i j))

end HadamardCount.Counting.Cyclotomic
end
end

section

noncomputable section
open scoped BigOperators ComplexConjugate
namespace HadamardCount.Counting
namespace Cyclotomic

/-- A complex embedding of the cyclotomic field fixing the rationals. -/
@[expose]
def complexEmbedding (q : ℕ) : field q →ₐ[ℚ] ℂ :=
  IsAlgClosed.lift

/-- The realizations of `G` over `𝒪`: matrices `A` with entries in `𝒪` and `A A* = G` after
the complex embedding. -/
@[expose]
def cyclotomicRealizations (q : ℕ) {t n : ℕ}
    (G : Matrix (Fin t) (Fin t) (O q)) : Set (Matrix (Fin t) (Fin n) (O q)) :=
  {A | complexEntries q (complexEmbedding q) A *
    (complexEntries q (complexEmbedding q) A).conjTranspose =
      complexEntries q (complexEmbedding q) G}

/-- The Butson Hadamard matrices of order `n`: complex matrices `H` whose entries are `q`-th
roots of unity, with `H H* = n I`. -/
@[expose]
def butsonHadamardMatrices (q n : ℕ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {H | (∀ i j, H i j ^ q = 1) ∧ H*H.conjTranspose=(n:ℂ) • (1:Matrix (Fin n) (Fin n) ℂ)}

end Cyclotomic
open _root_.HadamardCount.Counting.Cyclotomic

/-- Theorem 3.4. For every `q ≥ 1` (`NeZero q`) and `K ≥ 1` there is `C₃ > 0` (print's
`C₃(q, K)`) such that, for every `2 ≤ n`, `1 ≤ t ≤ n` and every Hermitian `G` over `𝒪` with
`Tr(G i i) ≤ K² n`, `log max(1, count) ≤ C₃ n² / log(3n)`; and for every `q ≥ 2` there is
`C_B > 0` (print's `C_B(q)`) with `log max(1, BH(n, q)) ≤ C_B n² / log(3n)` for every `n ≥ 2`. -/
@[expose]
def ButsonCyclotomicBound : Prop :=
  (∀ (q : ℕ) [NeZero q] (K : ℝ), 1 ≤ K → ∃ C₃ : ℝ, 0 < C₃ ∧
   ∀ n t : ℕ, 2 ≤ n → 1 ≤ t → t ≤ n → ∀ G : Matrix (Fin t) (Fin t) (O q),
   (complexEntries q (complexEmbedding q) G).conjTranspose =
     complexEntries q (complexEmbedding q) G →
   (∀ i, ((trace q (inc q (G i i)) : ℚ) : ℝ) ≤ K ^ 2 * (n : ℝ)) →
   logCount ((cyclotomicRealizations q (n := n) G).ncard) ≤
     C₃ * (n : ℝ) ^ 2 / Real.log (((3 : ℕ) : ℝ) * (n : ℝ))) ∧
  (∀ q : ℕ, 2 ≤ q → ∃ C_B : ℝ, 0 < C_B ∧ ∀ n : ℕ, 2 ≤ n →
   logCount ((butsonHadamardMatrices q n).ncard) ≤
     C_B * (n : ℝ) ^ 2 / Real.log (((3 : ℕ) : ℝ) * (n : ℝ)))

end HadamardCount.Counting
end
end

/-! ## Proposition 4.1 -/

namespace HadamardCount.Sharpness

open Matrix
open scoped BigOperators

/-- The rank over `ℚ` of an integer matrix. -/
@[expose]
noncomputable def intRank {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) : ℕ :=
  (A.map (Int.castRingHom ℚ)).rank

/-- The row selection matrix `P` of `p : [n] → [r]`: row `i` has its one `1` in column
`p i`. When `p` is surjective, every column has at least one `1`. -/
@[expose]
def selection {n r : ℕ} (p : Fin n → Fin r) : Matrix (Fin n) (Fin r) ℤ :=
  Matrix.of fun i j => if p i = j then 1 else 0

/-- Horizontal block concatenation `[F | A]`, with its `b + m` columns indexed by `Fin (b + m)`. -/
@[expose]
def hcat {R : Type*} {n b m : ℕ} (F : Matrix (Fin n) (Fin b) R)
    (A : Matrix (Fin n) (Fin m) R) : Matrix (Fin n) (Fin (b + m)) R :=
  Matrix.of fun i => Fin.append (F i) (A i)

/-- The square matrix `[F | PA]` of Proposition 4.1(1), for an `n × b` matrix `F` and an
`r × m` matrix `A`, with its `b + m` columns indexed by `Fin n` through `b + m = n`. -/
@[expose]
def signBlock {n b m r : ℕ} (hcols : b + m = n)
    (F : Matrix (Fin n) (Fin b) ℤ) (p : Fin n → Fin r)
    (A : Matrix (Fin r) (Fin m) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  (hcat F (selection p * A)).submatrix id (Fin.cast hcols.symm)

/-- Make an `n × n` matrix from an `r × r` matrix `G₀`. For `r ≤ n` this is `diag(G₀, 0)`.
For `r > n`, keep the leading `n × n` block. -/
@[expose]
def padGram {n r : ℕ} (G₀ : Matrix (Fin r) (Fin r) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j =>
    if hi : i.val < r then if hj : j.val < r then G₀ ⟨i.val,hi⟩ ⟨j.val,hj⟩ else 0 else 0

/-- The block realizations of `G` in Proposition 4.1(1) are the matrices `H = [F | PA]`
with `A` an `r × m` sign matrix and `HHᵀ = G`. If `F` is a sign matrix, these are sign
realizations. -/
@[expose]
def signBlockRealizations {n b m r : ℕ} (hcols : b+m=n)
    (F : Matrix (Fin n) (Fin b) ℤ) (p : Fin n → Fin r)
    (G : Matrix (Fin n) (Fin n) ℤ) :
    Set (Matrix (Fin n) (Fin n) ℤ) :=
  {H | rowGram H = G ∧
      ∃ A : Matrix (Fin r) (Fin m) ℤ, IsSignMatrix r m A ∧ H = signBlock hcols F p A}

section
open Filter Real
open scoped Topology BigOperators

/-- The number `b = ⌈log₂ n⌉` of columns of `F` in Proposition 4.1(1). -/
@[expose]
noncomputable def singularB (n : ℕ) : ℕ := ⌈Real.logb ((2 : ℕ) : ℝ) (n : ℝ)⌉₊

/-- The number `m = n - b` of columns of `PA` in Proposition 4.1(1). -/
@[expose]
noncomputable def singularM (n : ℕ) : ℕ := n - singularB n

/-- The number `r = ⌊2m / log₂ m⌋` of rows of `A` in Proposition 4.1(1). -/
@[expose]
noncomputable def singularR (n : ℕ) : ℕ :=
  ⌊((2 : ℕ) : ℝ) * (singularM n : ℝ) / Real.logb ((2 : ℕ) : ℝ) (singularM n : ℝ)⌋₊

/-- The rank `s = ⌊n log log n / (4 log n)⌋` of the Gram in Proposition 4.1(2). -/
@[expose]
noncomputable def traceCapS (n : ℕ) : ℕ :=
  ⌊(n : ℝ) * Real.log (Real.log (n : ℝ)) / (4 * Real.log (n : ℝ))⌋₊

end

section
open Filter Real Matrix
open scoped Topology BigOperators

/-- Proposition 4.1(1). There are `c₀ > 0` and `n₀` such that for every `n ≥ n₀`, with
`b = ⌈log₂ n⌉`, `m = n - b` and `r = ⌊2m / log₂ m⌋`, there are an `n × b` sign matrix `F`
with distinct rows, a surjective row selection `p : [n] → [r]` and `G₀ = A₀A₀ᵀ` for an
`r × m` sign matrix `A₀` such that `G = FFᵀ + PG₀Pᵀ` is symmetric, has rank less than `n` and
at most `n / (c₀ log n)`, and has at least `2^(c₀ n² / log n)` sign realizations `[F | PA]`.
Each of them has distinct rows. -/
@[expose]
def SingularGramLowerBound : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∃ (hcols : singularB n + singularM n = n)
      (F : Matrix (Fin n) (Fin (singularB n)) ℤ)
      (p : Fin n → Fin (singularR n))
      (G₀ : Matrix (Fin (singularR n)) (Fin (singularR n)) ℤ)
      (G : Matrix (Fin n) (Fin n) ℤ),
      IsSignMatrix n (singularB n) F ∧ Function.Injective F ∧ Function.Surjective p ∧
      (∃ A₀ : Matrix (Fin (singularR n)) (Fin (singularM n)) ℤ,
        IsSignMatrix (singularR n) (singularM n) A₀ ∧ rowGram A₀ = G₀) ∧
      G = rowGram F + selection p * G₀ * (selection p)ᵀ ∧ G.IsSymm ∧
      (intRank G < n ∧ (intRank G : ℝ) ≤ (n : ℝ) / (c₀ * Real.log (n : ℝ))) ∧
      ((2 : ℝ) ^ (c₀ * (n : ℝ) ^ 2 / Real.log (n : ℝ)) ≤
        ((signBlockRealizations hcols F p G).ncard : ℝ)) ∧
      (∀ H ∈ signBlockRealizations hcols F p G, Function.Injective H)

/-- Proposition 4.1(2). For every large `n`, with `s = ⌊n log log n / (4 log n)⌋`, there is
an `s × s` integer matrix `G₀` such that
`G = diag(G₀, 0)` is symmetric of rank exactly `s < n`, has `tr G ≤ n²`, and has at
least `exp(n² (log log n)² / (80 log n))` realizations as an `n × n` integer matrix. -/
@[expose]
def TraceCapLowerBound : Prop :=
  ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∃ (G₀ : Matrix (Fin (traceCapS n)) (Fin (traceCapS n)) ℤ)
      (G : Matrix (Fin n) (Fin n) ℤ),
      G = padGram G₀ ∧ G.IsSymm ∧ intRank G = traceCapS n ∧ intRank G < n ∧
      G.trace ≤ (n : ℤ)^2 ∧
      Real.exp ((1/80 : ℝ) * (n : ℝ)^2 * (Real.log (Real.log (n : ℝ)))^2 /
        Real.log (n : ℝ)) ≤ ((realizations n n G).ncard : ℝ)

end

end HadamardCount.Sharpness

/-! ## Theorem 4.4 -/

namespace HadamardCount.PartialHadamard

section
open Matrix
open scoped BigOperators

/-- `A` is a `t × n` partial Hadamard matrix: its entries are `±1` and `AAᵀ = nI_t`. No
relation between `t` and `n` is assumed. -/
@[expose]
def IsPartialHadamard (t n : ℕ) (A : Matrix (Fin t) (Fin n) ℤ) : Prop :=
  IsSignMatrix t n A ∧ A * Aᵀ = (n : ℤ) • (1 : Matrix (Fin t) (Fin t) ℤ)

/-- The sign of a Boolean coordinate: `1` for `true` and `-1` for `false`.
This is the sign map for every Boolean coordinate in the package. -/
@[expose]
def extensionSign (b : Bool) : ℤ := if b then 1 else -1

/-- The sign matrix of a `t`-tuple of Boolean words: entry `1` for `true` and `-1` for
`false`. Both the count `H(t, n)` and the row process of Section 4.2 use it. -/
@[expose]
def matrixOfWords {t n : ℕ} (b : Fin t → Fin n → Bool) : Matrix (Fin t) (Fin n) ℤ :=
  Matrix.of (fun i j => extensionSign (b i j))

open Classical in
/-- The set `𝓗(t, n)` of Section 4.2: the `t × n` partial Hadamard matrices, as the images of
the `t`-tuples of Boolean words whose sign matrix is partial Hadamard. -/
@[expose]
noncomputable def partialHadamardMatrices (t n : ℕ) : Finset (Matrix (Fin t) (Fin n) ℤ) :=
  ((Finset.univ : Finset (Fin t → Fin n → Bool)).filter
    (fun b => IsPartialHadamard t n (matrixOfWords b))).image matrixOfWords

/-- `H(t, n) = |𝓗(t, n)|`, the number of labelled `t × n` partial Hadamard matrices. -/
@[expose]
noncomputable def partialHadamardCount (t n : ℕ) : ℕ :=
  (partialHadamardMatrices t n).card

end

section
open Matrix
open scoped BigOperators Nat

/-- An element of `({±1}^t ⋊ S_t) × ({±1}^n ⋊ S_n)`: row signs, column signs, a row
permutation and a column permutation. -/
abbrev SignedOperations (t n : ℕ) :=
  (Fin t → Bool) × (Fin n → Bool) × Equiv.Perm (Fin t) × Equiv.Perm (Fin n)

/-- The matrix obtained from `A` by the signs and permutations of `g`. -/
@[expose]
def signedPermute {t n : ℕ} (A : Matrix (Fin t) (Fin n) ℤ) (g : SignedOperations t n) :
    Matrix (Fin t) (Fin n) ℤ :=
  Matrix.of (fun i j => extensionSign (g.1 i) * extensionSign (g.2.1 j) *
    A (g.2.2.1 i) (g.2.2.2 j))

/-- An element of `𝓗(t, n)`. -/
abbrev PartialHadamardMatrix (t n : ℕ) := ↥(partialHadamardMatrices t n)

/-- Reachability by independently signing and permuting rows and columns. -/
@[expose]
def signedPermuteEquivalent {t n : ℕ} (A B : PartialHadamardMatrix t n) : Prop :=
  ∃ g : SignedOperations t n, signedPermute A.val g = B.val

/-- `H_eq(t, n)`: the number of classes of `𝓗(t, n)` modulo row and column signed
permutations. -/
@[expose]
noncomputable def partialHadamardClassCount (t n : ℕ) : ℕ :=
  Nat.card (Quot (signedPermuteEquivalent (t := t) (n := n)))

end

/-- The normalized entropy `log₂ max(1, N) / (tn)` of a count `N` of `t × n` matrices. It is
`log₂ N / (tn)` when `N ≥ 1` and `0` when `N = 0`. -/
@[expose]
noncomputable def normalizedEntropy (count t n : ℕ) : ℝ :=
  Real.logb 2 (((max 1 count) : ℕ) : ℝ) / ((t : ℝ) * (n : ℝ))

/-- The normalized entropy of `H(t, n)`. -/
@[expose]
noncomputable def partialHadamardEntropy (t n : ℕ) : ℝ :=
  normalizedEntropy (partialHadamardCount t n) t n

/-- The normalized entropy of `H_eq(t, n)`. -/
@[expose]
noncomputable def partialHadamardClassEntropy (t n : ℕ) : ℝ :=
  normalizedEntropy (partialHadamardClassCount t n) t n

/-- The height rate `t log n / n`. Theorem 4.4 separates the heights by its size. -/
@[expose]
noncomputable def heightRate (t n : ℕ) : ℝ :=
  (t : ℝ) * Real.log (n : ℝ) / (n : ℝ)

section
open Filter
open scoped Topology

/-- Theorem 4.4; its conjuncts follow the three parts.

Part (1): `H(2, n) = 0` if `2 ∤ n`, and `H(t, n) = 0` for `t ≥ 3` if `4 ∤ n`.

Part (2): there are `0 < c_* < 2 log 2` and `C_* > 0` (the binders `cₛ` and `Cₛ`) with
`H(t, n) ≥ 2^(tn - t(t - 1)/4 · log₂(πn/8) - C_*(t + t³/n))` whenever `4 ∣ n` and
`1 ≤ t ≤ c_* n / log n`. Consider sequences with `n → ∞`, `4 ∣ n` and `1 ≤ t ≤ n`.
If `t log n / n → 0`, the normalized entropy of `H(t, n)` tends to `1`. If also
`t / log n → ∞`, the normalized entropy of `H_eq(t, n)` tends to `1`.
If `t log n / n ≤ c` eventually for some `0 < c ≤ c_*`, the normalized entropy of `H(t, n)`
is eventually positive. For each `ε > 0`, it is eventually at least `1 - c / (4 log 2) - ε`.
For `0 < c ≤ c_*`, `log H(⌊cn / log n⌋, n) ≥ (c log 2 / 8) n² / log n` for every large `n`
with `4 ∣ n`.

Part (3): there is `C' > 0` with `log max(1, H(t, n)) ≤ C' n² / log(3n)` for
`1 ≤ t ≤ n`, and the normalized entropy of `H(t, n)` tends to `0` if
`t log n / n → ∞`. -/
@[expose]
def PartialHadamardCountBounds : Prop :=
  (∀ n : ℕ, (¬ (2 ∣ n) → partialHadamardCount 2 n = 0) ∧
    (∀ t : ℕ, 3 ≤ t → ¬ (4 ∣ n) → partialHadamardCount t n = 0)) ∧
  (∃ cₛ Cₛ : ℝ, 0 < cₛ ∧ cₛ < 2 * Real.log 2 ∧ 0 < Cₛ ∧
    (∀ n t : ℕ, 4 ∣ n → 1 ≤ t →
      (t : ℝ) ≤ cₛ * (n : ℝ) / Real.log (n : ℝ) →
      (2 : ℝ)^((t : ℝ) * (n : ℝ) -
        ((t : ℝ) * ((t : ℝ) - 1) / 4) * Real.logb 2 (Real.pi * (n : ℝ) / 8) -
        Cₛ * ((t : ℝ) + (t : ℝ)^3 / (n : ℝ))) ≤
          (partialHadamardCount t n : ℝ)) ∧
    (∀ {n t : ℕ → ℕ}, Tendsto n atTop atTop → (∀ᶠ i in atTop, 4 ∣ n i) →
      (∀ᶠ i in atTop, 1 ≤ t i ∧ t i ≤ n i) →
      Tendsto (fun i => heightRate (t i) (n i)) atTop (𝓝 0) →
      Tendsto (fun i => partialHadamardEntropy (t i) (n i)) atTop (𝓝 1)) ∧
    (∀ {n t : ℕ → ℕ}, Tendsto n atTop atTop → (∀ᶠ i in atTop, 4 ∣ n i) →
      (∀ᶠ i in atTop, 1 ≤ t i ∧ t i ≤ n i) →
      Tendsto (fun i => heightRate (t i) (n i)) atTop (𝓝 0) →
      Tendsto (fun i => (t i : ℝ) / Real.log (n i : ℝ)) atTop atTop →
      Tendsto (fun i => partialHadamardClassEntropy (t i) (n i)) atTop (𝓝 1)) ∧
    (∀ {n t : ℕ → ℕ}, Tendsto n atTop atTop → (∀ᶠ i in atTop, 4 ∣ n i) →
      (∀ᶠ i in atTop, 1 ≤ t i ∧ t i ≤ n i) →
      ∀ c : ℝ, 0 < c → c ≤ cₛ → (∀ᶠ i in atTop, heightRate (t i) (n i) ≤ c) →
      (∀ ε : ℝ, 0 < ε →
        ∀ᶠ i in atTop, 1 - c / (4 * Real.log 2) - ε ≤ partialHadamardEntropy (t i) (n i)) ∧
      (∀ᶠ i in atTop, 0 < partialHadamardEntropy (t i) (n i))) ∧
    (∀ {n : ℕ → ℕ}, Tendsto n atTop atTop → (∀ᶠ i in atTop, 4 ∣ n i) →
      ∀ c : ℝ, 0 < c → c ≤ cₛ →
      ∀ᶠ i in atTop, (c * Real.log 2 / 8) * (n i : ℝ)^2 / Real.log (n i : ℝ) ≤
        Real.log (partialHadamardCount
          ⌊c * (n i : ℝ) / Real.log (n i : ℝ)⌋₊ (n i) : ℝ))) ∧
  (∃ C' : ℝ, 0 < C' ∧ ∀ t n : ℕ, 1 ≤ t → t ≤ n →
    Real.log (((max 1 (partialHadamardCount t n)) : ℕ) : ℝ) ≤
      C' * (n : ℝ)^2 / Real.log (3 * (n : ℝ))) ∧
  (∀ {n t : ℕ → ℕ}, Tendsto n atTop atTop →
    (∀ᶠ i in atTop, 1 ≤ t i ∧ t i ≤ n i) →
    Tendsto (fun i => heightRate (t i) (n i)) atTop atTop →
    Tendsto (fun i => partialHadamardEntropy (t i) (n i)) atTop (𝓝 0))

end

end HadamardCount.PartialHadamard

/-! ## The compared theorems -/

/-- Theorem 3.3: the bound on the realizations of `G` under the trace cap, the bound on its
sign realizations, and the bound on its realizations under the per-row cap. -/
theorem HadamardCount.Counting.single_scale_bound :
    HadamardCount.Counting.SingleScaleBound := by
  sorry

/-- Theorem 3.1: the bound on `H(n)` and the bound on the realizations of `G` under the
per-row cap. -/
theorem HadamardCount.Counting.multiscale_bound :
    HadamardCount.Counting.MultiscaleBound := by
  sorry

/-- Theorem 3.4: the bound on the realizations of a Hermitian Gram matrix over `ℤ[ζ_q]` and the
bound on `BH(n, q)`. -/
theorem HadamardCount.Counting.butson_cyclotomic_bound :
    HadamardCount.Counting.ButsonCyclotomicBound := by
  sorry

/-- Proposition 4.1(1): singular Grams with at least `2^(c₀ n² / log n)` sign realizations. -/
theorem HadamardCount.Sharpness.singular_gram_lower_bound :
    HadamardCount.Sharpness.SingularGramLowerBound := by
  sorry

/-- Proposition 4.1(2): singular Grams under the trace cap with at least
`exp(n² (log log n)² / (80 log n))` realizations. -/
theorem HadamardCount.Sharpness.trace_cap_lower_bound :
    HadamardCount.Sharpness.TraceCapLowerBound := by
  sorry

/-- Theorem 4.4: parts (1) to (3) for the `t × n` partial Hadamard matrices. -/
theorem HadamardCount.PartialHadamard.partial_hadamard_count :
    HadamardCount.PartialHadamard.PartialHadamardCountBounds := by
  sorry
