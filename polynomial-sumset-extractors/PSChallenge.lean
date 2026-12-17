module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/-! # Polynomial sumset extractors

A polynomial is uniform on its squarefree coefficient vectors.
The predicate Rare uses the exponent of the failure bound. In cubic extraction
b controls the bias and t controls the failure probability. Splitting allows any
bilinear correction and separate row and column functions. All probabilities are finite.
-/

public section
noncomputable section
open Classical

namespace PolynomialSums
/-- The binary field. -/
abbrev F := ZMod 2

/-- A binary word with n coordinates. -/
abbrev V (n : ℕ) := Fin n → F

/-- Squarefree monomials of degree at most D, including the empty product. -/
abbrev Term (n D : ℕ) := {s : Finset (Fin n) // s.card ≤ D}

/-- One independent binary coefficient per monomial in the uniform model. -/
abbrev Coeff (n D : ℕ) := Term n D → F
variable {n D : ℕ}
/-- Evaluation of a squarefree monomial. -/
@[expose] def mon (x : V n) (s : Finset (Fin n)) : F := ∏ i ∈ s, x i
/-- Evaluation of the polynomial with coefficient vector f. -/
@[expose] def eval (f : Coeff n D) (x : V n) : F :=
  ∑ s, f s * mon x s.val
/-- A derivative in each coordinate direction, in the original coordinates. -/
@[expose] def grad (f : Coeff n D) (x : V n) : V n :=
  fun i => eval f (x + Pi.single i 1) + eval f x

/-- The uniform probability of the predicate is at most two to the power minus b. -/
@[expose] def Rare {α : Type} [Fintype α] (P : α → Prop) (b : ℕ) : Prop :=
  Nat.card {x // P x} * 2 ^ b ≤ Fintype.card α

/-- On some rectangle of side sizes at least 2^k, a bilinear correction gives splitting. -/
@[expose] def Splits (k : ℕ) (u : V n → V n → F) : Prop :=
  ∃ (A B : Finset (V n)) (L : V n →ₗ[F] V n →ₗ[F] F) (r s : V n → F),
    2 ^ k ≤ A.card ∧ 2 ^ k ≤ B.card ∧
    ∀ x ∈ A, ∀ y ∈ B, u x y = L x y + r x + s y

/-- Some pair of sets of the indicated size has a monochromatic sumset. -/
@[expose] def Mono (k : ℕ) (f : Coeff n D) : Prop :=
  ∃ (A B : Finset (V n)) (c : F), 2 ^ k ≤ A.card ∧ 2 ^ k ≤ B.card ∧
    ∀ x ∈ A, ∀ y ∈ B, eval f (x + y) = c
/-- A prescribed map agrees with the gradient on at least two to the power k inputs. -/
@[expose] def Hits (k : ℕ) (R : V n → V n) (f : Coeff n D) : Prop :=
  2 ^ k ≤ Nat.card {x // grad f x = R x}

/-- The gradient graph has at least 2^k points in a translate of a half-dimensional space. -/
@[expose] def SectionHits (k : ℕ) (f : Coeff n D) : Prop :=
  ∃ (U : Submodule F (V n × V n)) (v : V n × V n),
    Module.finrank F U = n ∧ 2 ^ k ≤ Nat.card {x // (x, grad f x) - v ∈ U}

/-- The failure exponent b for prescribed gradients in dimension a. -/
@[expose] def GradientTail (d : ℕ) : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ a k b : ℕ, 1 ≤ k → k ≤ a → C * a ≤ k ^ d →
    C * b ≤ a * k ^ d → ∀ R : V a → V a,
    Rare (Hits (D := d + 1) k R) b

/-- Uniform upper bound, with one arbitrary mask chosen before the polynomial. -/
@[expose] def RectangleTail (d : ℕ) : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ n k b : ℕ, 1 ≤ k → k ≤ n → C * n ≤ k ^ d →
    C * b ≤ k ^ (d + 1) → ∀ g : V n → V n → F,
    Rare (fun f : Coeff n (d + 1) => Splits k (fun x y => eval f (x + y) + g x y)) b
/-- Tail bound for intersections of the gradient graph with all affine n-flats at once. -/
@[expose] def SectionTail (d : ℕ) : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ n k b : ℕ, 1 ≤ k → k ≤ n → C * n ≤ k ^ d →
    C * b ≤ k ^ (d + 1) → Rare (SectionHits (n := n) (D := d + 1) k) b
end PolynomialSums
namespace PolynomialSums
/-- A monochromatic sumset on a common flat gives a lower probability bound. -/
@[expose] def FlatWitness (d : ℕ) : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ n k : ℕ, 1 ≤ k → k ≤ n →
    Fintype.card (Coeff n (d + 1)) ≤
      Nat.card {f : Coeff n (d + 1) // Mono k f} * 2 ^ (C * k ^ (d + 1))

/-- At least one nonzero parity splits on some rectangle of the prescribed size. -/
@[expose] def ParityBad {n D m : ℕ} (k : ℕ) (g : V n → V n → V m)
    (f : Fin m → Coeff n D) : Prop :=
  ∃ w : V m, w ≠ 0 ∧
    Splits k (fun x y => eval (∑ i, w i • f i) (x + y) + ∑ i, w i * g x y i)

/-- Each extra output bit costs at most one bit in the failure exponent. -/
@[expose] def ParityTail (d : ℕ) : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ n k m b : ℕ, 1 ≤ k → k ≤ n → C * n ≤ k ^ d →
    C * (m + b) ≤ k ^ (d + 1) → ∀ g : V n → V n → V m,
    Rare (ParityBad (D := d + 1) k g) b

/-- Only degrees three and above can prevent splitting on a coordinate flat. -/
@[expose] def ParityCeiling (d : ℕ) : Prop :=
  ∀ n k m : ℕ, k ≤ n → ∀ f : Fin m → Coeff n (d + 1),
    ¬ ParityBad k 0 f → m ≤ ∑ j ∈ Finset.Icc 3 (d + 1), k.choose j
end PolynomialSums
namespace PolynomialSums
variable {a m l r h : ℕ}
/-- The evaluation of all squarefree monomials through degree j. -/
@[expose] def values (j : ℕ) (x : V a) : Coeff a j := fun s => mon x s.val
/-- Formal directional derivatives before reducing powers on the Boolean cube. -/
@[expose] def tangent (j : ℕ) (x z : V a) : Coeff a j :=
  fun s => ∑ i ∈ s.val, z i * mon x (s.val.erase i)
/-- Dimension of the linear span of the indicated vectors. -/
@[expose] def spanDim {E : Type} [AddCommGroup E] [Module F E] (S : Set E) : ℕ :=
  Module.finrank F (Submodule.span F S)

/-- Every large subset spans more than a quarter of the ambient dimension. -/
@[expose] def Spread (k : ℕ) (S : Finset (V a)) : Prop :=
  ∀ T ⊆ S, 2 ^ (k / 2) ≤ T.card → a < 4 * spanDim (T : Set (V a))

/-- A list of h linear forms in each of r blocks. -/
abbrev Forms (a r h : ℕ) := Fin r → Fin h → V a

/-- No coordinate is used in two distinct blocks. -/
@[expose] def DisjointBlocks (u : Forms a r h) : Prop :=
  ∀ i j : Fin r, i ≠ j → ∀ b c : Fin h, ∀ p : Fin a, u i b p = 0 ∨ u j c p = 0
/-- A vector of products with one form or the constant one chosen per block. -/
@[expose] def products (u : Forms a r h) (x : V a) : (Fin r → Option (Fin h)) → F :=
  fun w => ∏ i, match w i with
    | none => 1
    | some b => ∑ p, u i b p * x p

/-- A small-rank sublist contains at most twice its rank in positions. -/
@[expose] def Thin {E : Type} [AddCommGroup E] [Module F E]
    (k q : ℕ) (v : Fin l → E) : Prop :=
  ∀ I : Finset (Fin l), let s := spanDim (v '' (I : Set (Fin l)))
                        k * s ≤ 400 * q → I.card ≤ 2 * s

/-- The two conditions on the initial m rows. There are l columns. -/
@[expose] def Admissible (d k q : ℕ) (X : Fin l → V m) : Prop :=
  LinearIndependent F (fun i => values d (X i)) ∧
  ∃ (h : ℕ) (u : Forms m (d - 2) h), 100 * ((d - 2) * h) ≤ k ∧
    DisjointBlocks u ∧ Thin k q (fun i => products u (X i))

/-- A selection of m coordinates, in the order specified by the embedding. -/
@[expose] def project (e : Fin m ↪ Fin a) (X : Fin l → V a) : Fin l → V m :=
  fun i => X i ∘ e
/-- Count long lists admitting a suitable choice of initial rows. -/
@[expose] def Selection (d : ℕ) : Prop :=
  ∃ M K : ℕ, 0 < M ∧ ∀ a k q : ℕ, K ≤ k → k ≤ a → a ≤ k ^ d →
    1 ≤ q → M * q ≤ k ^ (d - 1) → ∀ S : Finset (V a), S.card = 2 ^ k → Spread k S →
    2 ^ (k * (a * q) / 2) ≤ Nat.card {X : Fin (a * q) → V a //
      (∀ i, X i ∈ S) ∧ ∃ e : Fin (a / 100) ↪ Fin a, Admissible d k q (project e X)}

/-- Count lists of directions whose tangents lie in a fixed space of dimension at most 4q. -/
@[expose] def DirectionBound (d : ℕ) : Prop :=
  ∃ K : ℕ, ∀ a k q : ℕ, K ≤ k → k ≤ a → 1 ≤ q →
    ∀ X : Fin (a * q) → V (a / 100), Admissible d k q X →
    ∀ W : Submodule F (Coeff (a / 100) (d - 1)), Module.finrank F W ≤ 4 * q →
    Nat.card {Z : Fin (a * q) → V (a / 100) //
      ∀ i, tangent (d - 1) (X i) (Z i) ∈ W} ≤ 2 ^ (k * (a * q) / 20)

/-- The derivative evaluations in the directions at the listed points sum to zero. -/
@[expose] def RelationAt (d : ℕ) (X Z : Fin l → V a) : Prop :=
  ∑ i, tangent (d + 1) (X i) (Z i) = 0

/-- Bound on pairs of lists and relations, with a fixed selection of initial rows. -/
@[expose] def RelationCount (d : ℕ) : Prop :=
  ∃ K : ℕ, ∀ a k q : ℕ, K ≤ k → k ≤ a → a ≤ k ^ d → 1 ≤ q → q ≤ k ^ (d - 1) →
    ∀ e : Fin (a / 100) ↪ Fin a,
    Nat.card {p : (Fin (a * q) → V a) × (Fin (a * q) → V a) //
      Admissible d k q (project e p.1) ∧ RelationAt d p.1 p.2} ≤
      2 ^ (a * (a * q) + k * (a * q) / 4)
end PolynomialSums
namespace PolynomialSums
/-- At least 2^h points give degree-j evaluation rank at least a constant times h^j. -/
@[expose] def EvaluationRank (j : ℕ) : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ a h : ℕ, 1 ≤ h → ∀ S : Finset (V a), 2 ^ h ≤ S.card →
    h ^ j ≤ C * spanDim (values j '' (S : Set (V a)))
/-- On a large subset of a spread set, rank retains a factor of the ambient dimension. -/
@[expose] def SpreadRank (d : ℕ) : Prop :=
  ∃ C K : ℕ, 0 < C ∧ ∀ a k : ℕ, K ≤ k → k ≤ a → ∀ S : Finset (V a),
    Spread k S → ∀ T ⊆ S, 2 ^ (k - 2) ≤ T.card →
      a * k ^ (d - 1) ≤ C * spanDim (values d '' (T : Set (V a)))

/-- At least 2^⌊k/2⌋ hits lie in a space of at most a quarter of the ambient dimension. -/
@[expose] def Concentrated {a D : ℕ} (k : ℕ) (R : V a → V a) (f : Coeff a D) : Prop :=
  ∃ T : Finset (V a), 2 ^ (k / 2) ≤ T.card ∧ 4 * spanDim (T : Set (V a)) ≤ a ∧
    ∀ x ∈ T, grad f x = R x

/-- The gradient tail estimate for hits in small linear spaces. -/
@[expose] def ConcentrationTail (d : ℕ) : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ a k b : ℕ, 1 ≤ k → k ≤ a → C * a ≤ k ^ d →
    C * b ≤ a * k ^ d → ∀ R : V a → V a,
    Rare (Concentrated (D := d + 1) k R) b

/-- A ratio of relation and array counts bounds simultaneous agreement on a list. -/
@[expose] def MomentBound (d : ℕ) : Prop :=
  ∀ a l : ℕ, ∀ X : Fin l → V a, ∀ R : V a → V a,
    Nat.card {f : Coeff a (d + 1) // ∀ i, grad f (X i) = R (X i)} * 2 ^ (a * l) ≤
      Fintype.card (Coeff a (d + 1)) * Nat.card {Z : Fin l → V a // RelationAt d X Z}
end PolynomialSums
namespace PolynomialSums
/-- Products from disjoint blocks retain rank on large subsets. At d = 2 the product is one. -/
@[expose] def BlockRank (d : ℕ) : Prop :=
  ∃ K L C : ℕ, 0 < K ∧ 0 < L ∧ 0 < C ∧
    ∀ a k : ℕ, K ≤ k → k ≤ a → a ≤ k ^ d → ∀ S : Finset (V a), S.card = 2 ^ k →
      ∃ (S₀ : Finset (V a)) (h : ℕ) (u : Forms a (d - 2) h) (A : Finset (Fin a)),
        S₀ ⊆ S ∧ 2 ^ (k - 1) ≤ S₀.card ∧
        100 * ((d - 2) * h) ≤ k ∧ DisjointBlocks u ∧
        300 * A.card ≤ a ∧ (∀ i b, ∀ p ∉ A, u i b p = 0) ∧
        ∀ T ⊆ S₀, 2 ^ (k - k / L) ≤ T.card →
          k ^ (d - 2) ≤ C * spanDim (products u '' (T : Set (V a)))
end PolynomialSums
namespace PolynomialSums
/-- A probability law on the binary cube of dimension `n`. -/
structure Law (n : ℕ) where
  /-- The probability of the word `x` is `mass x`. -/
  mass : V n → ℝ
  nonneg : ∀ x, 0 ≤ mass x
  total : ∑ x, mass x = 1
variable {n m : ℕ}
/-- Min-entropy of at least `k` bits means that every point has mass at most `2⁻ᵏ`. -/
@[expose] def Law.MinEntropyAtLeast (p : Law n) (k : ℕ) : Prop :=
  ∀ x, p.mass x * (2 : ℝ) ^ k ≤ 1
/-- The nontrivial additive character of the binary field. -/
@[expose] def bitSign (a : F) : ℝ := if a = 0 then 1 else -1
/-- Absolute bias of a binary phase on independent inputs with separate complex weights. -/
@[expose] def weightedBias (p q : Law n) (u v : V n → ℂ) (phase : V n → V n → F) : ℝ :=
  ‖∑ x, ∑ y, (p.mass x : ℂ) * q.mass y * u x * v y * bitSign (phase x y)‖

/-- The table factors through r binary coordinates. The factors need not be linear. -/
@[expose] def TableRankAtMost (r : ℕ) (H : V n → V n → F) : Prop :=
  ∃ U W : V n → V r, ∀ x y, H x y = U x ⬝ᵥ W y

/-- A rank-2h correction costs h bits in the cubic bias bound at splitting level l. -/
@[expose] def CubicBiasAt (C : ℕ) : Prop :=
  ∀ n k l b h : ℕ, 1 ≤ n → 1 ≤ l → l + h ≤ k → k ≤ n → 1 ≤ b →
    C * n * b ≤ (k - h - l) ^ 2 →
    ∀ f : Coeff n 3, ¬ Splits l (fun x y => eval f (x + y)) →
    ∀ p q : Law n, p.MinEntropyAtLeast k → q.MinEntropyAtLeast k →
    ∀ u v : V n → ℂ, (∀ x, ‖u x‖ ≤ 1) → (∀ y, ‖v y‖ ≤ 1) →
    ∀ H : V n → V n → F, TableRankAtMost (h + h) H →
    ∀ L : V n →ₗ[F] V n →ₗ[F] F,
      weightedBias p q u v (fun x y => eval f (x + y) + H x y + L x y) < 1 / (2 : ℝ) ^ b

/-- On an affine image, remove separate terms to get rank at most 2k. -/
@[expose] def CubicCeiling : Prop :=
  ∀ n k : ℕ, ∀ T : V k →ᵃ[F] V n, ∀ f : Coeff n 3,
    ∃ (H : V k → V k → F) (r s : V k → F), TableRankAtMost (k + k) H ∧
      ∀ x y, eval f (T (x + y)) = H x y + r x + s y
/-- The weighted bias bound holds with one positive absolute constant. -/
@[expose] def CubicBias : Prop :=
  ∃ C : ℕ, 0 < C ∧ CubicBiasAt C

/-- Joint distance from uniform output independent of the first source. -/
@[expose] def jointTV (p q : Law n) (out : V n → V n → V m) : ℝ :=
  (∑ x, ∑ z : V m,
    |(∑ y, if out x y = z then p.mass x * q.mass y else 0) - p.mass x / (2 : ℝ) ^ m|) / 2

/-- Use a separate factorization for each parity. Either summand may be revealed. -/
@[expose] def StrongCubicOutputAt (C : ℕ) : Prop :=
  ∀ n k l b h m : ℕ, 1 ≤ n → 1 ≤ l → l + h ≤ k → k ≤ n → 1 ≤ b →
    C * n * b ≤ (k - h - l) ^ 2 →
    ∀ f : Fin m → Coeff n 3,
    (∀ a : V m, a ≠ 0 → ¬ Splits l (fun x y => eval (∑ i, a i • f i) (x + y))) →
    ∀ p q : Law n, p.MinEntropyAtLeast k → q.MinEntropyAtLeast k →
    ∀ H : V n → V n → V m,
    (∀ a : V m, a ≠ 0 → TableRankAtMost (h + h) (fun x y => ∑ i, a i * H x y i)) →
    ∀ (L : Fin m → V n →ₗ[F] V n →ₗ[F] F) (r s : V n → V m),
      let out : V n → V n → V m :=
        fun x y i => eval (f i) (x + y) + H x y i + L i x y + r x i + s y i
      jointTV p q out ≤ ((2 : ℝ) ^ m - 1) / 2 ^ (b + 1) ∧
      jointTV q p (fun y x => out x y) ≤ ((2 : ℝ) ^ m - 1) / 2 ^ (b + 1)

/-- One positive absolute constant gives the joint error bound for all output lengths. -/
@[expose] def StrongCubicOutput : Prop :=
  ∃ C : ℕ, 0 < C ∧ StrongCubicOutputAt C
end PolynomialSums
namespace PolynomialSums
/-- Parity bias and joint distance after corrections that may depend on the sample. -/
@[expose] def Extracts {n m : ℕ} (k b h : ℕ) (f : Fin m → Coeff n 3) : Prop :=
  ∀ p q : Law n, p.MinEntropyAtLeast k → q.MinEntropyAtLeast k →
    (∀ a : V m, a ≠ 0 → ∀ u v : V n → ℂ, (∀ x, ‖u x‖ ≤ 1) → (∀ y, ‖v y‖ ≤ 1) →
      ∀ H : V n → V n → F, TableRankAtMost (h + h) H →
      ∀ L : V n →ₗ[F] V n →ₗ[F] F,
        weightedBias p q u v (fun x y => eval (∑ i, a i • f i) (x + y) + H x y + L x y) <
          1 / (2 : ℝ) ^ b) ∧
    (∀ H : V n → V n → V m,
    (∀ a : V m, a ≠ 0 → TableRankAtMost (h + h) (fun x y => ∑ i, a i * H x y i)) →
    ∀ (L : Fin m → V n →ₗ[F] V n →ₗ[F] F) (r s : V n → V m),
      let out : V n → V n → V m :=
        fun x y i => eval (f i) (x + y) + H x y i + L i x y + r x i + s y i
      jointTV p q out ≤ ((2 : ℝ) ^ m - 1) / 2 ^ (b + 1) ∧
      jointTV q p (fun y x => out x y) ≤ ((2 : ℝ) ^ m - 1) / 2 ^ (b + 1))
/-- At rank 2h the remaining k − h bits control the bias and failure exponents. -/
@[expose] def CubicExtraction : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ n k b h m t : ℕ, h < k → k ≤ n → 1 ≤ b →
    C * n * b ≤ (k - h) ^ 2 → C * (m + t) ≤ (k - h) ^ 3 →
    Rare (fun f : Fin m → Coeff n 3 => ¬ Extracts k b h f) t
end PolynomialSums
namespace PolynomialSums
/-- A linear program on n bits with s internal vertices in topological order. -/
structure Program (n s : ℕ) where
  /-- The initial vertex, which may already be a sink. -/
  root : Fin s ⊕ F
  /-- The linear form asked at each internal vertex. -/
  query : Fin s → V n →ₗ[F] F
  /-- The successor selected by the answer bit at an internal vertex. -/
  branch : Fin s → F → Fin s ⊕ F
  /-- Each edge between internal vertices increases the topological index. -/
  forward : ∀ (u : Fin s) (a : F) (v : Fin s), branch u a = .inl v → u < v

namespace Program
variable {n s : ℕ} (P : Program n s)
/-- Follow the branch labeled by the answer to the current query. Sinks stay fixed. -/
@[expose] def step (x : V n) : Fin s ⊕ F → Fin s ⊕ F
  | .inl u => P.branch u (P.query u x)
  | .inr c => .inr c

/-- Strict increase forces a sink in at most s steps from any starting vertex. -/
@[expose] def runFrom (x : V n) (v : Fin s ⊕ F) : F :=
  Sum.elim (fun _ => 0) id ((P.step x)^[s] v)

/-- The bit that the program outputs on input `x`. -/
@[expose] def run (x : V n) : F := P.runFrom x P.root
/-- A directed edge between internal vertices, irrespective of the query answer. -/
@[expose] def Edge (u v : Fin s) : Prop := ∃ a : F, P.branch u a = .inl v
/-- A directed path from the root reaches `v`. The path need not arise on any input. -/
@[expose] def Reachable (v : Fin s) : Prop :=
  ∃ r : Fin s, P.root = .inl r ∧ Relation.ReflTransGen P.Edge r v

/-- All internal vertices on paths from the root to `v`, including `v` when reachable. -/
@[expose] def ancestors (v : Fin s) : Set (Fin s) :=
  {u | P.Reachable u ∧ Relation.ReflTransGen P.Edge u v}
/-- All internal vertices on paths from `v` to a sink, including `v`. -/
@[expose] def descendants (v : Fin s) : Set (Fin s) :=
  {w | Relation.ReflTransGen P.Edge v w}

/-- The span of queries on all paths from the root through the current query. -/
@[expose] def past (v : Fin s) : Submodule F (V n →ₗ[F] F) :=
  Submodule.span F (P.query '' P.ancestors v)

/-- The span of queries from the current query through all possible continuations. -/
@[expose] def future (v : Fin s) : Submodule F (V n →ₗ[F] F) :=
  Submodule.span F (P.query '' P.descendants v)

/-- The spans are disjoint across edges and share just the query span at reachable vertices. -/
@[expose] def IsStrong : Prop :=
  (∀ u v, P.Edge u v → Disjoint (P.past u) (P.future v)) ∧
  ∀ v, P.Reachable v → P.past v ⊓ P.future v = Submodule.span F {P.query v}
/-- Each path from the root reads a bit at most once. The order may be adaptive. -/
@[expose] def IsCoordinate : Prop :=
  ∃ i : Fin s → Fin n, (∀ u, P.query u = LinearMap.proj (i u)) ∧
    ∀ u v, P.Edge u v → Disjoint (i '' P.ancestors u) (i '' P.descendants v)
end Program

/-- Adaptive read-once coordinate programs satisfy both strong read-once conditions. -/
@[expose] def CoordinateIsStrong : Prop :=
  ∀ (n s : ℕ) (P : Program n s), P.IsCoordinate → P.IsStrong

/-- No splitting on a large rectangle implies a size bound for exact strong programs. -/
@[expose] def StrongProgramLower : Prop :=
  ∀ (n k : ℕ) (f : V n → F), 1 ≤ k → 2 * k ≤ n →
    ¬ Splits k (fun x y => f (x + y)) →
    ∀ (s : ℕ) (P : Program n s), P.IsStrong → P.run = f →
      2 ^ n < 2 * s * 2 ^ (2 * k)

/-- One sign for each value of the second input, with uniform samples from large sets. -/
@[expose] def SumsetSignBound {n : ℕ} (k b : ℕ) (f : V n → F) : Prop :=
  ∀ A B : Finset (V n), 2 ^ k ≤ A.card → 2 ^ k ≤ B.card → ∀ h : V n → F,
    |(∑ x ∈ A, ∑ y ∈ B, if f (x + y) = h y then (1 : ℝ) else -1) /
      ((A.card : ℝ) * B.card)| ≤ 1 / 2 ^ b
/-- Uniform agreement with a strong program under the one-sided sign bound. -/
@[expose] def StrongProgramAgreement : Prop :=
  ∀ (n k b : ℕ) (f : V n → F), 1 ≤ k → 2 * k ≤ n → 1 ≤ b →
    SumsetSignBound k b f → ∀ (s : ℕ) (P : Program n s), P.IsStrong →
      (Nat.card {x : V n // P.run x = f x} : ℝ) / 2 ^ n ≤
        1 / 2 + 1 / 2 ^ (b + 1) + (s : ℝ) * 2 ^ (2 * k) / 2 ^ n

/-- An exact coordinate program merges identical residual polynomials. -/
@[expose] def CoordinateProgramUpper : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ G : ℕ,
    G ^ d ≤ d.factorial * n → d.factorial * n < (G + 1) ^ d →
    ∀ f : Coeff n (d + 1), ∃ (s : ℕ) (P : Program n s),
      P.IsCoordinate ∧ P.run = eval f ∧ s * 2 ^ G ≤ 2 ^ (n + d + 5)

/-- A typical polynomial needs a large program, even with adaptive coordinate order. -/
@[expose] def CoordinateProgramLower : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ G : ℕ, G ^ d ≤ d.factorial * n → d.factorial * n < (G + 1) ^ d →
    Rare (fun f : Coeff n (d + 1) =>
      ∃ (s : ℕ) (P : Program n s),
        P.IsCoordinate ∧ P.run = eval f ∧ s * 2 ^ (G + d + 6) < 2 ^ n) (G ^ 2 / 400)
end PolynomialSums
namespace PolynomialSums
variable {n D m : ℕ}
/-- Directions of the affine span of A, based at x₀ in A. -/
@[expose] def sideDirections (A : Finset (V n)) (x₀ : V n) : Submodule F (V n) :=
  Submodule.span F (Set.range fun x : A => (x : V n) - x₀)

/-- The direction space of A + B is the sum of the two direction spaces. -/
@[expose] def SumSpan (r : ℕ) (A B : Finset (V n)) : Prop :=
  ∃ x₀ ∈ A, ∃ y₀ ∈ B, r ≤
    Module.finrank F (↑(sideDirections A x₀ ⊔ sideDirections B y₀ : Submodule F (V n)))
/-- Splitting with minimum side size 2^k and sumset of affine dimension at least r. -/
@[expose] def SpanSplit (k r : ℕ) (u : V n → V n → F) : Prop :=
  ∃ (A B : Finset (V n)) (L : V n →ₗ[F] V n →ₗ[F] F) (v w : V n → F),
    2 ^ k ≤ A.card ∧ 2 ^ k ≤ B.card ∧ SumSpan r A B ∧
    ∀ x ∈ A, ∀ y ∈ B, u x y = L x y + v x + w y

/-- A constant sumset at the same size and dimension thresholds. -/
@[expose] def SpanMono (k r : ℕ) (f : Coeff n D) : Prop :=
  ∃ (A B : Finset (V n)) (c : F), 2 ^ k ≤ A.card ∧ 2 ^ k ≤ B.card ∧ SumSpan r A B ∧
    ∀ x ∈ A, ∀ y ∈ B, eval f (x + y) = c

/-- A nonzero output parity splits on a pair with the specified sumset dimension. -/
@[expose] def SpanParityBad (k r : ℕ) (g : V n → V n → V m)
    (f : Fin m → Coeff n D) : Prop :=
  ∃ w : V m, w ≠ 0 ∧
    SpanSplit k r (fun x y => eval (∑ i, w i • f i) (x + y) + ∑ i, w i * g x y i)

/-- At least 2^k hits in an affine n-flat with input projection dimension at least r. -/
@[expose] def ProjectedSection (k r : ℕ) (f : Coeff n D) : Prop :=
  ∃ (U : Submodule F (V n × V n)) (v : V n × V n),
    Module.finrank F U = n ∧
    r ≤ Module.finrank F (((LinearMap.fst F (V n) (V n)).comp U.subtype).range) ∧
    2 ^ k ≤ Nat.card {x // (x, grad f x) - v ∈ U}
/-- A fixed mask is allowed. The exponent improves linearly with the sumset dimension. -/
@[expose] def SpanTail : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ C : ℕ, 0 < C ∧ ∀ n k r b : ℕ, 1 ≤ k → k ≤ r → r ≤ n →
    C * n ≤ k ^ d → C * b ≤ r * k ^ d → ∀ g : V n → V n → F,
    Rare (fun f : Coeff n (d + 1) => SpanSplit k r (fun x y => eval f (x + y) + g x y)) b

/-- The unmasked lower bound has exponent proportional to r times k^d. -/
@[expose] def SpanLower : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ C : ℕ, 0 < C ∧ ∀ n k r : ℕ, 1 ≤ k → k ≤ r → r ≤ n →
    Fintype.card (Coeff n (d + 1)) ≤
      Nat.card {f : Coeff n (d + 1) // SpanMono k r f} * 2 ^ (C * r * k ^ d)

/-- Condition on a monochromatic sumset. Very large affine dimension is unlikely. -/
@[expose] def Localization : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ C : ℕ, 0 < C ∧ ∀ n k b : ℕ, 1 ≤ k → k ≤ n →
    C * n ≤ k ^ d → C * b ≤ k ^ (d + 1) →
    let N := Nat.card {f : Coeff n (d + 1) // Mono k f}
    0 < N ∧ Nat.card {f : Coeff n (d + 1) // SpanMono k (C * k + 1) f} * 2 ^ b ≤ N

/-- The sumset dimension pays for the number of parity tests and the failure exponent. -/
@[expose] def SpanParityTail : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ C : ℕ, 0 < C ∧ ∀ n k r m b : ℕ, 1 ≤ k → k ≤ r → r ≤ n →
    C * n ≤ k ^ d → C * (m + b) ≤ r * k ^ d → ∀ g : V n → V n → V m,
    Rare (SpanParityBad (D := d + 1) k r g) b
/-- Each extra direction adds at most the count of monomials of degrees two through d. -/
@[expose] def SpanParityCeiling : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ n k r m : ℕ, k ≤ r → r ≤ n → ∀ f : Fin m → Coeff n (d + 1),
    ¬ SpanParityBad k r 0 f →
    m ≤ (∑ j ∈ Finset.Icc 3 (d + 1), k.choose j) +
      (r - k) * ∑ j ∈ Finset.Icc 2 d, k.choose j

/-- Matching lower bound for the zero gradient prescription in ambient dimension a. -/
@[expose] def GradientLower : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ C : ℕ, 0 < C ∧ ∀ a k : ℕ, 1 ≤ k → k ≤ a →
    Fintype.card (Coeff a (d + 1)) ≤
      Nat.card {f : Coeff a (d + 1) // Hits k 0 f} * 2 ^ (C * a * k ^ d)

/-- The section tail with a lower bound on the dimension of the input projection. -/
@[expose] def ProjectedTail : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ C : ℕ, 0 < C ∧ ∀ n k r b : ℕ, 1 ≤ k → k ≤ r → r ≤ n →
    C * n ≤ k ^ d → C * b ≤ r * k ^ d →
    Rare (ProjectedSection (n := n) (D := d + 1) k r) b

/-- Complementary coordinate flats give a matching lower bound on the section tail. -/
@[expose] def ProjectedLower : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ C : ℕ, 0 < C ∧ ∀ n k r : ℕ, 1 ≤ k → k ≤ r → r ≤ n →
    Fintype.card (Coeff n (d + 1)) ≤
      Nat.card {f : Coeff n (d + 1) // ProjectedSection k r f} * 2 ^ (C * r * k ^ d)
end PolynomialSums
namespace PolynomialSums
namespace Statement
/-- Probability of a splitting on two large sets, for each fixed degree bound. -/
@[expose] def rectangleTail : Prop := ∀ d : ℕ, 2 ≤ d → RectangleTail d
/-- Lower bound from a common flat for each degree bound at least three. -/
@[expose] def flatWitness : Prop := ∀ d : ℕ, 2 ≤ d → FlatWitness d
/-- Failure probability for any nonzero parity at the given entropy threshold. -/
@[expose] def parityTail : Prop := ∀ d : ℕ, 2 ≤ d → ParityTail d
/-- Necessary output length bound for the parity condition without a mask. -/
@[expose] def parityCeiling : Prop := ∀ d : ℕ, 2 ≤ d → ParityCeiling d
/-- Tail bound for agreement with prescribed gradients in degree at most d + 1. -/
@[expose] def gradientTail : Prop := ∀ d : ℕ, 2 ≤ d → GradientTail d
/-- Tail bound for intersections between the gradient graph and an affine n-flat. -/
@[expose] def sectionTail : Prop := ∀ d : ℕ, 2 ≤ d → SectionTail d
/-- Evaluation rank on a large set for every positive degree. -/
@[expose] def evaluationRank : Prop := ∀ j : ℕ, 1 ≤ j → EvaluationRank j
/-- Evaluation rank on a large part of a spread set for each fixed degree. -/
@[expose] def spreadRank : Prop := ∀ d : ℕ, 2 ≤ d → SpreadRank d
/-- Uniform product rank after choosing blocks with disjoint coordinate supports. -/
@[expose] def blockRank : Prop := ∀ d : ℕ, 2 ≤ d → BlockRank d
/-- Lemma 3.3. Many lists from a spread set admit initial rows with both rank properties. -/
@[expose] def selection : Prop := ∀ d : ℕ, 2 ≤ d → Selection d
/-- Count of direction lists whose tangents all lie in a given small space. -/
@[expose] def directionBound : Prop := ∀ d : ℕ, 2 ≤ d → DirectionBound d
/-- Bound on simultaneous gradient hits in terms of tangent relations. -/
@[expose] def momentBound : Prop := ∀ d : ℕ, 2 ≤ d → MomentBound d
/-- Number of admissible list and relation pairs at fixed initial indices. -/
@[expose] def relationCount : Prop := ∀ d : ℕ, 2 ≤ d → RelationCount d
/-- Tail bound for gradient agreements concentrated in a small linear space. -/
@[expose] def concentrationTail : Prop := ∀ d : ℕ, 2 ≤ d → ConcentrationTail d
end Statement
end PolynomialSums
namespace PolynomialSums
variable {n D m : ℕ}
/-- Fix the mask before sampling. The bilinear form may depend on the polynomial. -/
@[expose] def WeightedSumTest (k b : ℕ) (g : V n → V n → F) (f : Coeff n D) : Prop :=
  ∀ p q : Law n, p.MinEntropyAtLeast k → q.MinEntropyAtLeast k →
    ∀ u v : V n → ℂ, (∀ x, ‖u x‖ ≤ 1) → (∀ y, ‖v y‖ ≤ 1) →
    ∀ L : V n →ₗ[F] V n →ₗ[F] F,
      weightedBias p q u v (fun x y => eval f (x + y) + g x y + L x y) ≤ 1 / (2 : ℝ) ^ b
/-- The fraction of zeros after correction is at most one half plus 2^(−b−1). -/
@[expose] def GridAgreement (k b : ℕ) (g : V n → V n → F) (f : Coeff n D) : Prop :=
  ∀ X Y : Finset (V n), 2 ^ k ≤ X.card → 2 ^ k ≤ Y.card →
    ∀ L : V n →ₗ[F] V n →ₗ[F] F,
      2 ^ (b + 1) * ((X ×ˢ Y).filter (fun z =>
        eval f (z.1 + z.2) + g z.1 z.2 + L z.1 z.2 = 0)).card ≤
        (2 ^ b + 1) * X.card * Y.card

/-- Weighted bias and agreement after a bilinear form and r separate products. -/
@[expose] def RobustSumTest (k b r : ℕ) (g : V n → V n → F) (f : Coeff n D) : Prop :=
  ∀ U W : V n → V r,
    WeightedSumTest k b (fun x y => g x y + U x ⬝ᵥ W y) f ∧
    GridAgreement k b (fun x y => g x y + U x ⬝ᵥ W y) f

/-- One constant works for 4 ≤ j ≤ D, with j the interpolation degree and 2sk the rank. -/
@[expose] def GridExtraction : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ j D n k b t w s : ℕ, 4 ≤ j → j ≤ D → 1 ≤ k → k ≤ n →
    1 ≤ b → 1 ≤ w → 1 ≤ s → C * j * w ≤ k → 2 ^ (6 * b) * (s * n) ≤ w ^ (j - 1) →
    2 ^ (2 * b) * s ≤ w ^ ((j - 2) / 2) → 2 ^ (2 * b) * t ≤ w ^ j →
    ∀ g : V n → V n → F, Rare (fun f : Coeff n D => ¬ RobustSumTest k b (2 * s * k) g f) t

/-- Each nonzero parity of the correction may have its own rank factorization. -/
@[expose] def GridOutputTest (k b width : ℕ) (g : V n → V n → V m) (f : Fin m → Coeff n D) : Prop :=
  (∀ a : V m, a ≠ 0 → RobustSumTest k b width (fun x y => ∑ i, a i * g x y i) (∑ i, a i • f i)) ∧
  (∀ p q : Law n, p.MinEntropyAtLeast k → q.MinEntropyAtLeast k →
    ∀ H : V n → V n → V m,
    (∀ a : V m, a ≠ 0 → TableRankAtMost width (fun x y => ∑ i, a i * H x y i)) →
    ∀ (L : Fin m → V n →ₗ[F] V n →ₗ[F] F) (r s : V n → V m),
      let out : V n → V n → V m :=
        fun x y i => eval (f i) (x + y) + (g x y i + H x y i) + L i x y + r x i + s y i
      jointTV p q out ≤ ((2 : ℝ) ^ m - 1) / 2 ^ (b + 1) ∧
      jointTV q p (fun y x => out x y) ≤ ((2 : ℝ) ^ m - 1) / 2 ^ (b + 1))
/-- One event controls all nonzero parities and extraction with either summand revealed. -/
@[expose] def GridOutput : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ j D n k b m t w s : ℕ, 4 ≤ j → j ≤ D → 1 ≤ k → k ≤ n →
    1 ≤ b → 1 ≤ w → 1 ≤ s → C * j * w ≤ k → 2 ^ (6 * b) * (s * n) ≤ w ^ (j - 1) →
    2 ^ (2 * b) * s ≤ w ^ ((j - 2) / 2) → 2 ^ (2 * b) * (m + t) ≤ w ^ j →
    ∀ g : V n → V n → V m, Rare (fun f : Fin m → Coeff n D =>
      ¬ GridOutputTest k b (2 * s * k) g f) t
end PolynomialSums
namespace PolynomialSums
/-- The first n inputs are the arguments of the target function. -/
@[expose] def mainBits (n m : ℕ) : V (n + m) →ₗ[F] V n :=
  LinearMap.pi fun i => LinearMap.proj (Fin.castAdd m i)

/-- Uniform average on a finite set. -/
@[expose] def uniformMean {α : Type} [Fintype α] (u : α → ℝ) : ℝ :=
  (∑ x, u x) / (Fintype.card α : ℝ)
variable {n m s a t h : ℕ}
/-- Span of queries on all paths from the root to v, excluding the query at v. -/
@[expose] def Program.strictPast (P : Program n s) (v : Fin s) : Submodule F (V n →ₗ[F] F) :=
  Submodule.span F (P.query '' {u | u ∈ P.ancestors v ∧ u ≠ v})

/-- In the weak model each reachable query is new relative to all its predecessors. -/
@[expose] def Program.IsWeak (P : Program n s) : Prop :=
  ∀ v, P.Reachable v → P.query v ∉ P.strictPast v

/-- Absolute correlation on a uniform input, including m independent auxiliary bits. -/
@[expose] def programCorrelation (f : V n → F) (P : Program (n + m) s) : ℝ :=
  |uniformMean fun x => bitSign (f (mainBits n m x) + P.run x)|
/-- Uniform error probability with no auxiliary inputs. -/
@[expose] def programError (f : V n → F) (P : Program n s) : ℝ :=
  (Nat.card {x : V n // P.run x ≠ f x} : ℝ) / 2 ^ n
/-- With a uniform index the value at every point is a uniform t-bit word. -/
@[expose] def UniformRows (g : V h → V a →ᵃ[F] V t) : Prop :=
  ∀ x y, Nat.card {i : V h // g i x = y} * 2 ^ t = 2 ^ h
/-- All the maps have the same linear part. -/
@[expose] def ParallelRows (g : V h → V a →ᵃ[F] V t) : Prop :=
  ∀ i j, (g i).linear = (g j).linear
/-- The sign on a section may depend arbitrarily on its index. -/
@[expose] def sectionScore (f : V n → F) (T : (V a × V t) ≃ₗ[F] V n)
    (g : V h → V a →ᵃ[F] V t) (σ : V h → F) (x : V a) : ℝ :=
  uniformMean fun i => bitSign (σ i + f (T (x, g i x)))
/-- Fewer than 2^k rows have score above the threshold in absolute value. -/
@[expose] def SectionTest (parallelOnly : Bool) (t k b : ℕ) (f : V n → F) : Prop :=
  ∀ a h : ℕ, a + t = n → ∀ (T : (V a × V t) ≃ₗ[F] V n)
    (g : V h → V a →ᵃ[F] V t) (σ : V h → F),
    UniformRows g → (parallelOnly = true → ParallelRows g) →
    Nat.card {x : V a // 1 / (2 : ℝ) ^ b < |sectionScore f T g σ x|} < 2 ^ k
/-- A simultaneous bound for all program sizes and all numbers of auxiliary bits. -/
@[expose] def ProgramBound (strong : Bool) (t k b : ℕ) (f : V n → F) : Prop :=
  ∀ m s : ℕ, ∀ P : Program (n + m) s, (if strong then P.IsStrong else P.IsWeak) →
    programCorrelation f P ≤ 1 / (2 : ℝ) ^ b +
      2 * ((s : ℝ) + 1) * 2 ^ (k + t) / 2 ^ n
/-- Transfer the parallel and arbitrary section tests to the strong and weak models. -/
@[expose] def TestTransfer : Prop :=
  ∀ n t k b : ℕ, 1 ≤ t → 1 ≤ k → k + t ≤ n →
    ∀ (mode : Bool) (f : V n → F), SectionTest mode t k b f → ProgramBound mode t k b f
/-- Failure probability for the unrestricted section test at bias 2⁻ᵇ. -/
@[expose] def WeakSections : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ C : ℕ, 0 < C ∧ ∀ n t k b q : ℕ, 1 ≤ b → 1 ≤ t →
    C * 2 ^ (2 * b) * n ≤ t ^ d → C * 2 ^ (2 * b) * t ≤ k → k + t ≤ n →
    C * 2 ^ (2 * b) * q ≤ k ^ 2 * t ^ d →
    Rare (fun f : Coeff n (d + 2) => ¬ SectionTest false t k b (eval f)) q
/-- The weak model at prescribed correlation, for degree at most d + 2. -/
@[expose] def WeakProgramLower : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ C : ℕ, 0 < C ∧ ∀ n t k b q : ℕ, 1 ≤ b → 1 ≤ t →
    C * 2 ^ (2 * b) * n ≤ t ^ d → C * 2 ^ (2 * b) * t ≤ k → k + t ≤ n →
    C * 2 ^ (2 * b) * q ≤ k ^ 2 * t ^ d →
    Rare (fun f : Coeff n (d + 2) => ¬ ProgramBound false t k b (eval f)) q
/-- Deterministic weak approximation of every polynomial. The saving is linear for cubics. -/
@[expose] def WeakProgramUpper : Prop :=
  ∀ d b : ℕ, 1 ≤ d → 1 ≤ b → ∃ C N : ℕ, 0 < C ∧
    ∀ n t : ℕ, N ≤ n → 1 ≤ t → C * t ^ d ≤ n →
    ∀ f : Coeff n (d + 2), ∃ (s : ℕ) (P : Program n s),
      P.IsWeak ∧ programError (eval f) P ≤ 1 / (2 : ℝ) ^ b ∧ s * 2 ^ t ≤ 2 ^ n
/-- Outside a small space, all translates have small derivative bias under perturbations. -/
@[expose] def GoodDirections {d : ℕ} (t b : ℕ) (f : Coeff n (d + 1)) : Prop :=
  ∀ U : Submodule F (V n), Module.finrank F U = t →
    ∃ E : Submodule F (V n), U ≤ E ∧ Module.finrank F E < 2 * t ∧
    ∀ a ∉ E, ∀ (z : V n) (p : Coeff n d),
      |uniformMean fun y : U =>
        bitSign (eval f (z + y.val + a) + eval f (z + y.val) +
          eval p (z + y.val + a) + eval p (z + y.val))| ≤ 1 / (2 : ℝ) ^ b
/-- Failure probability of the simultaneous directional estimate. -/
@[expose] def DirectionTail : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ C : ℕ, 0 < C ∧ ∀ n t b q : ℕ, 1 ≤ t → 2 * t ≤ n →
    C * n ≤ t ^ d → C * b ≤ t → C * q ≤ t ^ (d + 1) →
    Rare (fun f : Coeff n (d + 1) => ¬ GoodDirections t b f) q
/-- Directional bias implies the parallel section test for every lower-degree perturbation. -/
@[expose] def DirectionTest : Prop :=
  ∀ d n t b : ℕ, 1 ≤ t → 2 * t ≤ n → ∀ f : Coeff n (d + 1),
    GoodDirections t (2 * b + 1) f →
    ∀ p : Coeff n d, SectionTest true t (t + 2 * b) b (fun x => eval f x + eval p x)
/-- Size-dependent correlation for strong programs with arbitrary auxiliary bits. -/
@[expose] def StrongCorrelation : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ C : ℕ, 0 < C ∧ ∀ n t b q : ℕ, 1 ≤ t → 2 * (t + b) ≤ n →
    C * n ≤ t ^ d → C * b ≤ t → C * q ≤ t ^ (d + 1) →
    Rare (fun f : Coeff n (d + 1) => ∃ p : Coeff n d,
      ¬ ProgramBound true t (t + 2 * b) b (fun x => eval f x + eval p x)) q
end PolynomialSums
namespace PolynomialSums
/-- A pair of input laws and weights for the supremum at entropy k. -/
@[expose] def BiasInputs {n : ℕ} (k : ℕ) (p q : Law n) (u v : V n → ℂ) : Prop :=
  p.MinEntropyAtLeast k ∧ q.MinEntropyAtLeast k ∧ (∀ x, ‖u x‖ ≤ 1) ∧ (∀ y, ‖v y‖ ≤ 1)
/-- The supremum in the definition of weighted bias is attained, including at k = n. -/
@[expose] def BiasAttained : Prop :=
  ∀ n k : ℕ, k ≤ n → ∀ H : V n → V n → F,
    ∃ (p q : Law n) (u v : V n → ℂ), BiasInputs k p q u v ∧
      ∀ (a b : Law n) (r s : V n → ℂ), BiasInputs k a b r s →
        weightedBias a b r s H ≤ weightedBias p q u v H
/-- One choice of signs controls the larger distance with a summand revealed. -/
@[expose] def BiasRevealed : Prop :=
  ∀ n : ℕ, ∀ (p q : Law n) (H : V n → V n → F),
    ∃ u v : V n → ℂ, (∀ x, ‖u x‖ ≤ 1) ∧ (∀ y, ‖v y‖ ≤ 1) ∧
      let out : V n → V n → V 1 := fun x y _ => H x y
      2 * max (jointTV p q out) (jointTV q p (fun y x => out x y)) ≤ weightedBias p q u v H
/-- Parameters giving the two rank scales, with failure exponent at least n. -/
@[expose] def GridRate : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ j D n k b : ℕ, 4 ≤ j → j ≤ D → 1 ≤ k → k ≤ n → 1 ≤ b →
    let w := k / (C * j)
    2 ^ (6 * b) * n ≤ w ^ (j - 1) →
    let s := min (w ^ (j - 1) / (2 ^ (6 * b) * n)) (w ^ ((j - 2) / 2) / 2 ^ (2 * b))
    let t := w ^ j / 2 ^ (2 * b)
    1 ≤ s ∧ n ≤ t ∧ ∀ g : V n → V n → F,
      Rare (fun f : Coeff n D => ¬ ∀ r : ℕ, r ≤ 2 * s * k → RobustSumTest k b r g f) t
/-- Cost of the point lists, rank factors, signs and bilinear form on a square grid. -/
@[expose] def GridPrice : Prop :=
  ∀ n r b T : ℕ, 2 ^ (2 * b + 8) * (n + r + 1) ≤ T →
    2 ^ (2 * b + 6) * (2 * n * T + 2 * r * T + 2 * T + n ^ 2) ≤ T ^ 2
/-- All values of the gradient at one point have the same number of preimages. -/
@[expose] def GradientUniform : Prop :=
  ∀ n D : ℕ, 1 ≤ D → ∀ x y : V n,
    Nat.card {f : Coeff n D // grad f x = y} * 2 ^ n = Fintype.card (Coeff n D)
/-- Cubic output of up to half the bias exponent with joint error at most 2^(-m-1). -/
@[expose] def CubicRate : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ n k h m : ℕ, h < k → k ≤ n → 2 * C * n ≤ (k - h) ^ 2 →
    let b := (k - h) ^ 2 / (C * n)
    let t := (k - h) ^ 3 / C
    1 ≤ m → 2 * m ≤ b →
    (((2 : ℝ) ^ m - 1) / 2 ^ (b + 1) ≤ 1 / 2 ^ (m + 1)) ∧
    Rare (fun f : Fin m → Coeff n 3 => ¬ Extracts k b h f) t
/-- One cubic gives weighted, rectangle and one-sided sign estimates. -/
@[expose] def CubicBitRate : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ n k h : ℕ, h < k → k ≤ n → 2 * C * n ≤ (k - h) ^ 2 →
    let b := (k - h) ^ 2 / (C * n)
    let t := (k - h) ^ 3 / C
    Rare (fun f : Coeff n 3 => ¬ ((∀ r : ℕ, r ≤ h + h → RobustSumTest k b r 0 f) ∧
      SumsetSignBound k b (eval f))) t
/-- A correction of rank at most twice the entropy attains bias one for every cubic. -/
@[expose] def CubicSaturation : Prop :=
  ∀ n k : ℕ, k ≤ n → ∀ f : Coeff n 3,
    ∃ (p : Law n) (u v : V n → ℂ) (H : V n → V n → F),
      BiasInputs k p p u v ∧ TableRankAtMost (k + k) H ∧
      weightedBias p p u v (fun x y => eval f (x + y) + H x y) = 1
end PolynomialSums
namespace PolynomialSums
/-- A lower-degree perturbation gives bias above `2⁻ᵇ`. -/
@[expose] def BiasedCompletion {n d : ℕ} (b : ℕ) (f : Coeff n d) : Prop :=
  ∃ p : Coeff n (d - 1),
    1 / (2 : ℝ) ^ b < |uniformMean fun x => bitSign (eval f x + eval p x)|
/-- A translate and a lower-degree perturbation violate the bound in this direction. -/
@[expose] def BadDirection {n d : ℕ} (b : ℕ) (f : Coeff n (d + 1))
    (U : Submodule F (V n)) (a : V n) : Prop :=
  ∃ (z : V n) (p : Coeff n d),
    1 / (2 : ℝ) ^ b < |uniformMean fun y : U =>
      bitSign (eval f (z + y.val + a) + eval f (z + y.val) +
        eval p (z + y.val + a) + eval p (z + y.val))|
/-- At fixed positive degree, one bound covers all choices of lower coefficients. -/
@[expose] def CompletionTail (d : ℕ) : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ t b q : ℕ, C * b ≤ t → C * q ≤ t ^ d →
    Rare (fun f : Coeff t d => BiasedCompletion b f) q
/-- Some subset gains a factor proportional to k in rank under quadratic evaluation. -/
@[expose] def CodeGrowth (d : ℕ) : Prop :=
  ∃ C K : ℕ, 0 < C ∧ 0 < K ∧ ∀ a k : ℕ, K ≤ k → a ≤ k ^ d →
    ∀ A : Finset (V a), 2 ^ k ≤ A.card → ∃ T ⊆ A,
      let r := spanDim (T : Set (V a))
      1 ≤ r ∧ r * k ≤ C * spanDim (values 2 '' (T : Set (V a)))
/-- Each reachable query has a witness in `U` that kills all its strict ancestors. -/
@[expose] def Program.WeakOn {n m : ℕ} (P : Program n m) (U : Submodule F (V n)) : Prop :=
  ∀ v, P.Reachable v → ∃ z ∈ U, P.query v z ≠ 0 ∧
    ∀ u ∈ P.ancestors v, u ≠ v → P.query u z = 0
/-- The same exceptional set works for every value of the previous answers. -/
@[expose] def MaskCost (s : ℕ) (B : (V s → F) → ℝ) : Prop :=
  (∀ g, 0 ≤ B g ∧ B g ≤ 1) ∧
  (∀ (g : V s → F) (c : F), B (fun w => g w + c) = B g) ∧
  ∀ (g : V s → F) (n : ℕ) (U : Submodule F (V n))
    (W : V n →ᵃ[F] V s) (L : V n →ᵃ[F] F),
    (∀ w, ∃ z ∈ U, W.linear z = w ∧ L.linear z = 0) →
    ∃ (m : ℕ) (P : Program n m) (E : Finset (V s)),
      m < 2 ^ s ∧ P.WeakOn U ∧ (E.card : ℝ) / 2 ^ s ≤ B g ∧
      ∀ z, W z ∉ E → P.run z = g (W z) + L z
/-- On each polynomial truth table the cost is small after a uniform linear addition. -/
@[expose] def SmallMaskCost : Prop :=
  ∀ D k : ℕ, 1 ≤ D → 1 ≤ k → ∃ s : ℕ, 1 ≤ s ∧
    ∃ B : (V s → F) → ℝ, MaskCost s B ∧ ∀ g : Coeff s D,
      (uniformMean fun l : V s => B (fun w => eval g w + l ⬝ᵥ w)) ≤ 1 / (2 : ℝ) ^ k
end PolynomialSums
namespace PolynomialSums
/-- Exact strong programs computing a typical polynomial require many vertices. -/
@[expose] def ExactStrongTail : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ C : ℕ, 0 < C ∧ ∀ n k q : ℕ, 1 ≤ k → 2 * k ≤ n →
    C * n ≤ k ^ d → C * q ≤ k ^ (d + 1) →
    Rare (fun f : Coeff n (d + 1) => ∃ (s : ℕ) (P : Program n s),
      P.IsStrong ∧ P.run = eval f ∧ 2 * s * 2 ^ (2 * k) ≤ 2 ^ n) q
/-- Compare a deterministic construction with smaller programs that may use random bits. -/
@[expose] def SizeWindow {n : ℕ} (strong : Bool) (A T b : ℕ) (f : V n → F) : Prop :=
  (∃ (s : ℕ) (P : Program n s), (if strong then P.IsStrong else P.IsWeak) ∧
    programError f P ≤ 1 / (2 : ℝ) ^ b ∧ s * 2 ^ (T / A) ≤ 2 ^ n) ∧
  ∀ m s : ℕ, ∀ P : Program (n + m) s, (if strong then P.IsStrong else P.IsWeak) →
    (s + 1) * 2 ^ (A * T) ≤ 2 ^ n →
    programCorrelation f P ≤ 1 / (2 : ℝ) ^ b ∧
    (1 - 1 / (2 : ℝ) ^ b) / 2 ≤ programError (fun x => f (mainBits n m x)) P
/-- The strong saving has order T, the integer dth root of n for degree d + 1. -/
@[expose] def StrongWindow : Prop :=
  ∀ d b : ℕ, 2 ≤ d → 2 ≤ b → ∃ A N : ℕ, 0 < A ∧
    ∀ n T : ℕ, N ≤ n → 1 ≤ T → T ^ d ≤ n → n < (T + 1) ^ d →
      Rare (fun f : Coeff n (d + 1) => ¬ SizeWindow true A T b (eval f)) (T ^ (d + 1))
/-- The weak saving has order T, the integer dth root of n for degree d + 2. -/
@[expose] def WeakWindow : Prop :=
  ∀ d b : ℕ, 2 ≤ d → 2 ≤ b → ∃ A N : ℕ, 0 < A ∧
    ∀ n T : ℕ, N ≤ n → 1 ≤ T → T ^ d ≤ n → n < (T + 1) ^ d →
      Rare (fun f : Coeff n (d + 2) => ¬ SizeWindow false A T b (eval f)) (T ^ (d + 2))
/-- Sufficient budget for correlation at most two to the power 1 minus b. -/
@[expose] def SmallBudget : Prop :=
  ∀ n k t b s : ℕ, (s + 1) * 2 ^ (k + t + b + 1) ≤ 2 ^ n →
    1 / (2 : ℝ) ^ b + 2 * ((s : ℝ) + 1) * 2 ^ (k + t) / 2 ^ n ≤ 2 / 2 ^ b
/-- Simultaneous bias bound after changing all lower-degree coefficients. -/
@[expose] def CompletionBound : Prop :=
  ∀ d : ℕ, 1 ≤ d → CompletionTail d
/-- Fix the space and list first. Each direction may use its own translate and perturbation. -/
@[expose] def IndependentBadTail : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ C : ℕ, 0 < C ∧ ∀ n t h b q : ℕ, C * b ≤ t → C * q ≤ t ^ d →
    ∀ (U : Submodule F (V n)) (a : Fin h → V n), Module.finrank F U = t →
      LinearIndependent F (U.mkQ ∘ a) →
      Rare (fun f : Coeff n (d + 1) => ∀ i, BadDirection b f U (a i)) (h * q)
/-- Some subset has large quadratic rank relative to its positive linear rank. -/
@[expose] def QuadraticRows : Prop :=
  ∀ d : ℕ, 2 ≤ d → CodeGrowth d
/-- A test bounded by one transfers from a law to one member of a nearby mixture.
The hypothesis bounds the sum of absolute discrepancies, twice variation distance. -/
@[expose] def GridTransfer : Prop :=
  ∀ N M : ℕ, ∀ (p : Fin N → ℝ) (q : Fin M → Fin N → ℝ) (w : Fin M → ℝ)
    (s : Fin N → ℝ) (δ : ℝ), (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 → (∀ x, |s x| ≤ 1) →
    (∑ x, |p x - ∑ i, w i * q i x|) ≤ δ →
    |(∑ x, p x * s x) - ∑ i, w i * ∑ x, q i x * s x| ≤ δ ∧
    (2 * δ < ∑ x, p x * s x → ∃ i, δ < ∑ x, q i x * s x)
/-- Adding a bilinear form costs at most the ambient dimension in binary rank. -/
@[expose] def BilinearRank : Prop :=
  ∀ n r : ℕ, ∀ (H : V n → V n → F) (L : V n →ₗ[F] V n →ₗ[F] F),
    TableRankAtMost r H → TableRankAtMost (r + n) (fun x y => H x y + L x y)
/-- The seventh power followed by a nonzero binary form has degree at most three.
On large rectangles no correction of rank below twice the side entropy can split it.
With extra entropy the same corrections allow only small weighted bias. -/
@[expose] def SeventhPower : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ (n : ℕ) (K : Type) [Field K] [Algebra F K]
    (e : V n ≃ₗ[F] K) (T : K →ₗ[F] F), T ≠ 0 →
    ∃ f : Coeff n 3, (∀ x, eval f x = T ((e x) ^ 7)) ∧
      ∀ l r : ℕ, n + 5 ≤ 2 * l → l ≤ n → r < 2 * l →
      ∀ H : V n → V n → F, TableRankAtMost r H →
      ¬ Splits l (fun x y => eval f (x + y) + H x y) ∧
      ∀ k b : ℕ, l ≤ k → k ≤ n → 1 ≤ b → C * n * b ≤ (k - l) ^ 2 →
      ∀ p q : Law n, p.MinEntropyAtLeast k → q.MinEntropyAtLeast k →
      ∀ u v : V n → ℂ, (∀ x, ‖u x‖ ≤ 1) → (∀ y, ‖v y‖ ≤ 1) →
      ∀ L : V n →ₗ[F] V n →ₗ[F] F,
        weightedBias p q u v (fun x y => eval f (x + y) + H x y + L x y) < 1 / (2 : ℝ) ^ b
/-- One level below the cutoff every component splits after a low-rank correction
in dimensions at least seven. In positive dimensions divisible by four a
square-invariant component suffices, including in dimension four. -/
@[expose] def SeventhBoundary : Prop :=
  ∀ n l : ℕ, 0 < n → l = n / 2 + 2 →
    ∀ (K : Type) [Field K] [Algebra F K] (e : V n ≃ₗ[F] K),
    let admits := fun T : K →ₗ[F] F =>
      ∃ H : V n → V n → F, TableRankAtMost (2 * l - 2) H ∧
        Splits l (fun x y => T ((e (x + y)) ^ 7) + H x y)
    (7 ≤ n → ∀ T : K →ₗ[F] F, T ≠ 0 → admits T) ∧
      (4 ∣ n → ∃ T : K →ₗ[F] F, T ≠ 0 ∧ (∀ z : K, T (z ^ 2) = T z) ∧ admits T)
/-- A surjective binary linear image of the seventh power gives joint extraction
with either input revealed. Each parity has its own rank budget below twice the
splitting level, in addition to the bilinear and separate changes. -/
@[expose] def SeventhOutput : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ n l k b m : ℕ, n + 5 ≤ 2 * l → l ≤ k → k ≤ n →
    1 ≤ b → C * n * b ≤ (k - l) ^ 2 →
    ∀ (K : Type) [Field K] [Algebra F K] (e : V n ≃ₗ[F] K) (T : K →ₗ[F] V m),
    Function.Surjective T →
    ∀ p q : Law n, p.MinEntropyAtLeast k → q.MinEntropyAtLeast k →
    ∀ H : V n → V n → V m,
    (∀ a : V m, a ≠ 0 → TableRankAtMost (2 * l - 1) (fun x y => ∑ i, a i * H x y i)) →
    ∀ (L : Fin m → V n →ₗ[F] V n →ₗ[F] F) (r s : V n → V m),
      let out : V n → V n → V m :=
        fun x y i => T ((e (x + y)) ^ 7) i + H x y i + L i x y + r x i + s y i
      jointTV p q out ≤ ((2 : ℝ) ^ m - 1) / 2 ^ (b + 1) ∧
      jointTV q p (fun y x => out x y) ≤ ((2 : ℝ) ^ m - 1) / 2 ^ (b + 1)
end PolynomialSums
namespace PolynomialSums
/-- At rank at most the entropy threshold, twelve bits above half the dimension
give one-bit joint error below a tenth for any nonzero seventh-power component. -/
@[expose] def SeventhCollision : Prop :=
  ∀ (n R : ℕ) (K : Type) [Field K] [Algebra F K]
    (e : V n ≃ₗ[F] K) (T : K →ₗ[F] F), T ≠ 0 →
    ∀ (p q : Law n) (H : V n → V n → F), TableRankAtMost R H →
    ∀ L : V n →ₗ[F] V n →ₗ[F] F,
      let g := fun x y => T ((e (x + y)) ^ 7) + H x y + L x y
      let c := ∑ x, p.mass x ^ 2
      let d := ∑ y, q.mass y ^ 2
      (∀ u v : V n → ℂ, (∀ x, ‖u x‖ ≤ 1) → (∀ y, ‖v y‖ ≤ 1) →
        weightedBias p q u v g ^ 2 ≤
          Real.sqrt (17 * (2 : ℝ) ^ (n + R) * c * d ^ 2) +
          Real.sqrt ((2 : ℝ) ^ (n / 2 + 2) * c)) ∧
      ∀ k : ℕ, R ≤ k → n + 24 ≤ 2 * k → p.MinEntropyAtLeast k → q.MinEntropyAtLeast k →
        let out : V n → V n → V 1 := fun x y _ => g x y
        max (jointTV p q out) (jointTV q p (fun y x => out x y)) < 1 / 10
/-- In even dimension each seventh-power component vanishes on sums
from a half-dimensional subspace that may depend on the component. -/
@[expose] def SeventhHalf : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ (K : Type) [Field K] [Algebra F K]
    (e : V (2 * m) ≃ₗ[F] K) (T : K →ₗ[F] F), T ≠ 0 →
    ∃ A : Submodule F (V (2 * m)), Module.finrank F A = m ∧
      ∀ x ∈ A, ∀ y ∈ A, T ((e (x + y)) ^ 7) = 0
/-- Theorem 1.1. Weighted extraction and agreement under bilinear and low-rank changes. -/
theorem grid_extraction : GridExtraction := by sorry
/-- Theorem 1.1. Simultaneous parity bounds and joint distance for a tuple. -/
theorem grid_output : GridOutput := by sorry
/-- Theorem 1.2. For one fixed mask, the splitting exponent grows linearly in the span. -/
theorem span_tail : SpanTail := by sorry
/-- Theorem 1.2. Monochromatic sumsets attain the order of the exponent without a mask. -/
theorem span_lower : SpanLower := by sorry
/-- Theorem 1.2. For k^d ≥ Cn the splitting tail at level k allows one fixed mask. -/
theorem rectangle_tail : Statement.rectangleTail := by sorry
/-- Theorem 1.2. A common flat realizes the matching lower bound. -/
theorem flat_witness : Statement.flatWitness := by sorry
/-- Theorem 1.2. Given a monochromatic sumset, very large span is unlikely. -/
theorem localization : Localization := by sorry
/-- Corollary 1.3. Testing all nonzero parities costs one exponent bit per output bit. -/
theorem span_parity_tail : SpanParityTail := by sorry
/-- Corollary 1.3. Directions beyond the k-flat add only degrees two through d on it. -/
theorem span_parity_ceiling : SpanParityCeiling := by sorry
/-- Corollary 1.3. Specialize the parity bound to the minimum span. -/
theorem parity_tail : Statement.parityTail := by sorry
/-- Corollary 1.3. Unmasked nonsplitting bounds output length by a monomial count. -/
theorem parity_ceiling : Statement.parityCeiling := by sorry
/-- Theorem 2.1. For k^d ≥ Ca and Cb ≤ ak^d the probability of at least 2^k hits
for a fixed gradient prescription is at most 2^(−b). -/
theorem gradient_tail : Statement.gradientTail := by sorry
/-- Theorem 2.1. The zero prescription gives a matching probability lower bound. -/
theorem gradient_lower : GradientLower := by sorry
/-- Corollary 2.2. The section exponent grows with the dimension of the input projection. -/
theorem projected_tail : ProjectedTail := by sorry
/-- Corollary 2.2. Complementary coordinate flats attain the order of the exponent. -/
theorem projected_lower : ProjectedLower := by sorry
/-- Corollary 2.2. One bound covers all affine n-flats at k^d ≥ Cn. -/
theorem section_tail : Statement.sectionTail := by sorry
/-- Lemma 3.1. At least 2^h points give evaluation rank of order h^j or larger. -/
theorem evaluation_rank : Statement.evaluationRank := by sorry
/-- Lemma 3.1. A large part of a spread set retains a dimension factor in rank. -/
theorem spread_rank : Statement.spreadRank := by sorry
/-- Lemma 3.2. Disjoint blocks give high product rank on every large retained subset. -/
theorem block_rank : Statement.blockRank := by sorry
/-- Lemma 3.3. Many lists from a spread set admit initial rows with both rank properties. -/
theorem selection : Statement.selection := by sorry
/-- Lemma 3.4. Admissibility limits the direction lists in a small tangent space. -/
theorem direction_bound : Statement.directionBound := by sorry
/-- Lemma 4.1. Counting tangent relations bounds agreement at a fixed list. -/
theorem moment_bound : Statement.momentBound := by sorry
/-- Lemma 4.2. Count admissible lists and their relations at fixed row indices. -/
theorem relation_count : Statement.relationCount := by sorry
/-- Lemma 4.3. A small space containing many prescribed hits is unlikely. -/
theorem concentration_tail : Statement.concentrationTail := by sorry
/-- Theorem 5.1. The gap k − h − l controls the weighted bias after corrections. -/
theorem cubic_bias : CubicBias := by sorry
/-- Theorem 5.1. Separate terms and rank at most 2k suffice on an affine image of a k-space. -/
theorem cubic_ceiling : CubicCeiling := by sorry
/-- Corollary 5.2. Sum the parity bounds to control joint distance with either input. -/
theorem strong_cubic_output : StrongCubicOutput := by sorry
/-- Corollary 5.3. After a rank-2h correction the effective entropy is k − h. -/
theorem cubic_extraction : CubicExtraction := by sorry
/-- Theorem 6.1. Every adaptive read-once coordinate program is strongly read-once. -/
theorem coordinate_is_strong : CoordinateIsStrong := by sorry
/-- Theorem 6.1. Resistance to splitting forces large exact strong programs. -/
theorem strong_program_lower : StrongProgramLower := by sorry
/-- Theorem 6.1. A sign test bounds agreement with small strong programs. -/
theorem strong_program_agreement : StrongProgramAgreement := by sorry
/-- Theorem 6.2. Every polynomial admits the stated exact coordinate size saving. -/
theorem coordinate_program_upper : CoordinateProgramUpper := by sorry
/-- Theorem 6.2. A typical polynomial limits the saving even under adaptive order. -/
theorem coordinate_program_lower : CoordinateProgramLower := by sorry
/-- Theorem 7.1. Size-dependent correlation bound under lower-degree changes. -/
theorem strong_correlation : StrongCorrelation := by sorry
/-- Theorem 7.1. Correlation bound for weak programs at a prescribed advantage. -/
theorem weak_program_lower : WeakProgramLower := by sorry
/-- Theorem 7.1. Deterministic weak approximation of every polynomial, including cubics. -/
theorem weak_program_upper : WeakProgramUpper := by sorry
/-- Lemma 7.2. Parallel and general tests control strong and weak programs respectively. -/
theorem test_transfer : TestTransfer := by sorry
/-- Lemma 7.3. Derivative bias is small outside a space of dimension below 2t. -/
theorem direction_tail : DirectionTail := by sorry
/-- Lemma 7.3. The direction bound gives the parallel test after any lower-degree change. -/
theorem direction_test : DirectionTest := by sorry
/-- Lemma 7.4. At degree D ≥ 4 the bound permits C·4^b·q ≤ k²·t^(D−2). -/
theorem weak_sections : WeakSections := by sorry
/-- On the entropy domain the weighted supremum is a maximum. -/
theorem bias_attained : BiasAttained := by sorry
/-- One pair of weights gives at least twice either one-bit joint distance. -/
theorem bias_revealed : BiasRevealed := by sorry
/-- The optimized rank and failure bounds hold simultaneously for all smaller ranks. -/
theorem grid_rate : GridRate := by sorry
/-- The listed corrections fit the square-grid budget at large list length. -/
theorem grid_price : GridPrice := by sorry
/-- For any positive degree bound the gradient is uniform at each fixed point. -/
theorem gradient_uniform : GradientUniform := by sorry
/-- The cubic estimate permits half as many output bits as the bias exponent. -/
theorem cubic_rate : CubicRate := by sorry
/-- The one-bit cubic estimate gives the signed and rectangle tests. -/
theorem cubic_bit_rate : CubicBitRate := by sorry
/-- At binary rank twice the entropy every cubic admits a correction giving bias one. -/
theorem cubic_saturation : CubicSaturation := by sorry
/-- Above the entropy threshold, splitting controls the chance of a small exact strong program. -/
theorem exact_strong_tail : ExactStrongTail := by sorry
/-- The fixed-error strong size bounds match in the order of the saving. -/
theorem strong_window : StrongWindow := by sorry
/-- For degree at least four the fixed-error weak size bounds match in the order of the saving. -/
theorem weak_window : WeakWindow := by sorry
/-- An explicit size condition gives a correlation bound of twice the leading term. -/
theorem small_budget : SmallBudget := by sorry
/-- One tail bound covers all lower-degree completions. -/
theorem completion_bound : CompletionBound := by sorry
/-- For h fixed directions independent modulo the space, the bad-list exponent is hq. -/
theorem independent_bad_tail : IndependentBadTail := by sorry
/-- In polynomial dimension large row sets contain a subset of high relative quadratic rank. -/
theorem quadratic_rows : QuadraticRows := by sorry
/-- At suitable dimension a uniform linear perturbation makes the mean exceptional cost small. -/
theorem affine_mask_cost : SmallMaskCost := by sorry
/-- Section 1. A real test transfers to one member of a nearby mixture. -/
theorem grid_transfer : GridTransfer := by sorry
/-- Section 5. A bilinear correction needs at most n more coordinates. -/
theorem bilinear_rank : BilinearRank := by sorry
/-- Theorem 5.4. Seventh powers on large rectangles and under low-rank changes. -/
theorem seventh_power : SeventhPower := by sorry
/-- Proposition 5.5. The sharp dimension boundary for the seventh power. -/
theorem seventh_boundary : SeventhBoundary := by sorry
/-- Corollary 5.6. Joint extraction from a surjective binary linear image of the seventh power. -/
theorem seventh_output : SeventhOutput := by sorry
/-- Theorem 5.7. A collision bound gives joint error below 1/10 when each min-entropy is
at least k, 2k ≥ n + 24 and the additional correction has rank at most k. -/
theorem seventh_collision : SeventhCollision := by sorry
/-- Proposition 5.8. Vanishing on a half-dimensional subspace. -/
theorem seventh_half : SeventhHalf := by sorry
end PolynomialSums
