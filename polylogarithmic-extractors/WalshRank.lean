module

/- Extracted from Inner Product against Low Probabilistic Rank, commit 18bf05d.
   See PROVENANCE.md for the omitted declarations and changes to headings. -/

public import OAIWireData
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Field.ZMod

/-! # Definitions for the Walsh estimates -/

public section
noncomputable section

/-! ## Inner product and probabilistic rank

Matrices sampled to compute a sign may have arbitrary complex entries on failure.
One distribution, with possibly irrational weights, must meet the error bound at every entry.
-/

section
open Classical
namespace WalshRank

/-- An input on one side of the communication problem. -/
abbrev Word (n : ℕ) := Fin n → ZMod 2

/-- Complex matrices on two binary inputs. -/
abbrev CM (n : ℕ) := Matrix (Word n) (Word n) ℂ

/-- A real table on the two inputs. -/
abbrev Table (n : ℕ) := Word n → Word n → ℝ

variable {n : ℕ}

/-- Inner product modulo two in the sign convention. -/
@[expose] def walsh (x y : Word n) : ℝ :=
  if (∑ i, x i * y i) = 0 then 1 else -1

/-- Every output is a sign. -/
@[expose] def IsSign (f : Table n) : Prop :=
  ∀ x y, f x y = 1 ∨ f x y = -1

/-- Signed uniform correlation with inner product. -/
@[expose] def corr (f : Table n) : ℝ :=
  (∑ x, ∑ y, walsh x y * f x y) / (2 : ℝ) ^ (2 * n)

/-- Pointwise probabilistic rank using finitely many random outcomes. -/
@[expose] def PRankOn {U V : Type} (F : U → V → ℝ)
    (r : ℕ) (ε : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (p : Ω → ℝ) (M : Ω → Matrix U V ℂ),
    (∀ ω, 0 ≤ p ω) ∧ (∑ ω, p ω) = 1 ∧ (∀ ω, (M ω).rank ≤ r) ∧
    ∀ x y, (∑ ω, if M ω x y = (F x y : ℂ) then 0 else p ω) ≤ ε

/-- Pointwise probabilistic rank on two binary inputs. -/
@[expose] def PRank (f : Table n) (r : ℕ) (ε : ℝ) : Prop :=
  PRankOn f r ε

/-- Number of entries that pass a test. -/
@[expose] def entries (P : Word n → Word n → Prop) : ℕ :=
  Nat.card {z : Word n × Word n // P z.1 z.2}

/-- Number of disagreements of two complex matrices. -/
@[expose] def changes (X B : CM n) : ℕ :=
  entries fun x y => X x y ≠ B x y

/-- The relative support bound, with a real exponent. -/
@[expose] def Sparse (k : ℕ) (A : ℝ) (n : ℕ) : Prop :=
  (k : ℝ) * (2 : ℝ) ^ A ≤ (2 : ℝ) ^ (2 * n)

/-- Sum of the squared entry norms. -/
@[expose] def energy (X : CM n) : ℝ :=
  ∑ x, ∑ y, ‖X x y‖ ^ 2

/-- Squared absolute cosine with the Walsh matrix. -/
@[expose] def cosSq (X : CM n) : ℝ :=
  ‖∑ x, ∑ y, (walsh x y : ℂ) * X x y‖ ^ 2 / ((2 : ℝ) ^ (2 * n) * energy X)

/-- The rank cutoff, expressed on the logarithmic scale. -/
@[expose] def cutoff (n : ℕ) (A : ℝ) : ℝ := Real.sqrt (A * n / 8)

/-- The sparse perturbation inequality for normalized Walsh overlap. -/
@[expose] def OverlapBound : Prop :=
  ∀ (n : ℕ) (A : ℝ) (X B : CM n), 0 < A → A ≤ n → X ≠ 0 →
    Sparse (changes X B) A n → (B.rank : ℝ) ≤ (2 : ℝ) ^ cutoff n A →
    cosSq X < (2 : ℝ) ^ (1 - 3 * A / 32)

/-- The logarithmic rank parameter. -/
@[expose] def logSize (r : ℕ) : ℝ := Real.logb 2 (2 * (r : ℝ))

end WalshRank
end

/-! ## Amplification, fixing the coins and sign overlap -/

section
open Classical
namespace WalshRank

/-- Amplification with independent samples, expressed as a pointwise prediction. -/
@[expose] def Amplify : Prop :=
  ∀ (n r k : ℕ) (f : Table n), 1 ≤ r → 1 ≤ k → IsSign f → PRank f r (1 / 3) →
    PRank f ((2 * r) ^ (32 * k)) ((2 : ℝ) ^ k)⁻¹

/-- An entrywise real table viewed as a complex matrix. -/
@[expose] def liftTable {n : ℕ} (f : Table n) : CM n :=
  Matrix.of fun x y => (f x y : ℂ)

/-- Selecting one outcome from a pointwise guarantee. -/
@[expose] def FixCoins : Prop :=
  ∀ (n r k : ℕ) (f : Table n) (Ω : Type) (_ : Fintype Ω) (p : Ω → ℝ) (M : Ω → CM n),
    (∀ ω, 0 ≤ p ω) → (∑ ω, p ω) = 1 → (∀ ω, (M ω).rank ≤ r) →
    (∀ x y, (∑ ω, if M ω x y = (f x y : ℂ) then 0 else p ω) ≤ ((2 : ℝ) ^ k)⁻¹) →
    ∃ ω, 0 < p ω ∧ (M ω).rank ≤ r ∧ Sparse (changes (liftTable f) (M ω)) k n

/-- A sign matrix has squared normalized overlap equal to squared uniform correlation. -/
@[expose] def SignOverlap : Prop :=
  ∀ (n : ℕ) (f : Table n), IsSign f →
    liftTable f ≠ 0 ∧ cosSq (liftTable f) = corr f ^ 2 ∧ |corr f| ≤ 1

end WalshRank
end

/-! ## Planar wires and the comparison rectangle -/

section
open Classical OAI.NumberTheory.Transcendence.Tensor
namespace WalshRank.Bridge

/-- Two labels from the same alphabet. -/
abbrev Pair (A : Type) := A × A
/-- Two pairs giving the four endpoints of the signal wires. -/
abbrev Gate (A : Type) := Pair A × Pair A
/-- Signal endpoints and a pair of auxiliary labels at each of two middle sites. -/
abbrev Stage (A : Type) := Gate A × Pair (Pair A)
/-- A complex matrix indexed on both sides by the same alphabet. -/
abbrev PhaseMat (A : Type) := A → A → ℂ

variable {A : Type}

/-- The matrix entry when each pair of signal labels agrees, and zero otherwise. -/
@[expose]
def phase (M : PhaseMat A) (z : Gate A) : ℂ :=
  if z.1.1 = z.1.2 ∧ z.2.1 = z.2.2 then M z.1.1 z.2.1 else 0

/-- Tensor product of the corner array with a wire carrying two labels. -/
@[expose]
def charged (M : PhaseMat A) : Stage A → ℂ :=
  tmul (phase M) (wire (Pair A) ℂ)

/-- A point of the plane given by its two real coordinates. -/
@[expose]
def xy (x y : ℝ) : Plane := !₂[x,y]
/-- Rectangle corner at height one and horizontal coordinate −s/2. -/
@[expose]
def top (s : ℝ) : Plane := xy (-s/2) 1
/-- Rectangle corner at height zero and horizontal coordinate −s/2. -/
@[expose]
def bot (s : ℝ) : Plane := xy (-s/2) 0
/-- Midpoint of the top edge of the rectangle. -/
@[expose]
def cent : Plane := xy 0 1

/-- Data visible at a single site, represented by equality of all the indices there. -/
abbrev View (X : Type) := Plane → X → X → Prop

/-- Two assignments agree at a site if they agree on the label at each end located there. -/
@[expose] def wireView (W : Wires Plane) : View W.Index :=
  fun z x y => ∀ i,
    (z = W.src i → (x i).1 = (y i).1) ∧ (z = W.dst i → (x i).2 = (y i).2)

/-- Apply a product of local linear maps to the wires, summing over every wire index. -/
@[expose] def ImageAt {X : Type} (V : View X) (T : X → ℂ) (P : ℝ) : Prop :=
  ∃ W : Wires Plane, W.cost ≤ P ∧
    ∃ f : W.Index × X → ℂ,
      (∃ (S : Finset Plane) (c : ℂ) (a : Plane → W.Index × X → ℂ),
        (∀ z i j, wireView W z i.1 j.1 ∧ V z i.2 j.2 → a z i = a z j) ∧
        ∀ i, f i = c * ∏ z ∈ S, a z i) ∧
      ∀ x, T x = ∑ᶠ y, W.tensor ℂ y * f (y, x)

/-- Short sums of exact supplies for all sufficiently large tensor powers.
Each summand has its own wire system. All logarithms are binary. -/
@[expose] def Cost {X : Type} (V : View X) (T : X → ℂ) (P : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℕ in Filter.atTop,
    ∃ (I : Type) (_ : Fintype I) (Z : I → (Fin t → X) → ℂ),
      (Fintype.card I : ℝ) ≤ (2 : ℝ) ^ (ε * t) ∧
      (∀ i, ImageAt (fun z x y => ∀ a, V z (x a) (y a)) (Z i) ((P + ε) * t)) ∧
      tpow T t = ∑ i, Z i

/-- The four corners and two middle sites. The middle pair carries two wires. -/
@[expose] def corners (s : ℝ) (A : Type) : View (Stage A) :=
  fun z x y =>
    (((z = top s → x.1.1.1 = y.1.1.1) ∧ (z = bot s → x.1.1.2 = y.1.1.2)) ∧
      ((z = top (-s) → x.1.2.1 = y.1.2.1) ∧ (z = bot (-s) → x.1.2.2 = y.1.2.2))) ∧
    ((z = cent → x.2.1 = y.2.1) ∧ (z = 0 → x.2.2 = y.2.2))

/-- The normalized squared overlap is small whenever the rectangle is cheap. -/
@[expose] def ChargedTest : Prop :=
  ∀ (n : ℕ) (X : CM n) (s P : ℝ), 1 ≤ n → X ≠ 0 → 0 < s →
    Cost (corners s (Word n)) (charged X) P →
      cosSq X ≤ (2 : ℝ) ^ ((P - (3 + Real.sqrt (1+s^2)) * n) / (1+s))

/-- The energy of a two-variable coefficient array. -/
@[expose] def mass2 {A : Type} [Fintype A] (f : PhaseMat A) : ℝ :=
  ∑ i, ∑ j, ‖f i j‖^2

end WalshRank.Bridge
end

/-! ## Products of predictions and sums of inputs -/

section
open Classical
namespace WalshRank

/-- Pointwise rank of a product with a single error budget for all factors. -/
@[expose] def ProductRank : Prop :=
  ∀ (n r k : ℕ) (I : Type) [Fintype I] (f : I → Table n),
    1 ≤ r → (∀ i, IsSign (f i)) → (∀ i, PRank (f i) r (1/3)) →
    PRank (fun x y => ∏ i, f i x y)
      ((2*r) ^ (66 * (2 * Fintype.card I + k))) ((2:ℝ)^k)⁻¹

/-- Relative density bound on the sum of independent labels. -/
@[expose] def SumBound {U : Type} [Fintype U] {n : ℕ}
    (p : ℕ) (μ : U → ℝ) (a : U → Word n) (D : ℝ) : Prop :=
  ∀ z : Word n,
    (∑ x : Fin p → U, if ∑ i, a (x i) = z then ∏ i, μ (x i) else 0) ≤ D / 2 ^ n

/-- Two successive applications of Jensen's inequality, followed by a single Walsh test. -/
@[expose] def SumTest : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (n p r : ℕ) (U V : Type) [Fintype U] [Fintype V]
    (μ : U → ℝ) (ν : V → ℝ) (a : U → Word n) (b : V → Word n)
    (D E : ℝ) (F : U → V → ℝ) (u : U → ℝ) (v : V → ℝ),
    1 ≤ n → 1 ≤ p → Even p → 1 ≤ r →
    (∀ x, 0 ≤ μ x) → (∑ x, μ x) = 1 → (∀ y, 0 ≤ ν y) → (∑ y, ν y) = 1 →
    0 < D → 0 < E → SumBound p μ a D → SumBound p ν b E →
    (∀ x y, F x y = 1 ∨ F x y = -1) → PRankOn F r (1/3) →
    (∀ x, |u x| ≤ 1) → (∀ y, |v y| ≤ 1) →
    |∑ x, ∑ y, μ x * ν y * u x * v y * F x y * walsh (a x) (b y)| ^ (p^2) ≤
      D * E * (2:ℝ) ^ ((p:ℝ)^2 - c * n / logSize r ^ 2)

end WalshRank
end

/-! ## Formulas on disjoint unions of equality tests

The sign -1 encodes true. Negation is free. Depth bounds the number of OR gates
on a path. The size parameter bounds fan-in, so unfolding a circuit is allowed.
-/

section
open Classical
namespace WalshRank
namespace Gates

variable {n : ℕ}

/-- Sign of a proposition, with true encoded by minus one. -/
@[expose] def phase (p : Prop) : ℝ := if p then -1 else 1

/-- The disjoint union of at most t equality tests on separate labels. -/
@[expose] def Leaf (t : ℕ) (f : Table n) : Prop :=
  IsSign f ∧ ∃ (m : ℕ), m ≤ t ∧ ∃ u v : Fin m → Word n → ℕ,
    ∀ x y, f x y = 1 - 2 * ∑ i, (if u i x = v i y then (1 : ℝ) else 0)

/-- Disjunction of a list of sign-valued tables. -/
@[expose] def gate {m : ℕ} (g : Fin m → Table n) : Table n :=
  fun x y => phase (∃ i, g i x y = -1)

/-- At most d AND or OR gates per path, fan-in at most S and up to t tests per leaf.
Negations do not add to the depth. -/
inductive Computes (S t : ℕ) : ℕ → Table n → Prop where
  /-- Inputs have depth zero and may be used at any higher depth. -/
  | input {d : ℕ} {f : Table n} (h : Leaf t f) : Computes S t d f
  /-- Negating a wire preserves depth. -/
  | neg {d : ℕ} {f : Table n} (h : Computes S t d f) : Computes S t d (-f)
  /-- An OR gate above m subformulas. -/
  | join {m d : ℕ} (g : Fin m → Table n) (hm : m ≤ S)
      (hg : ∀ i, Computes S t d (g i)) : Computes S t (d+1) (gate g)

/-- Equality of labels on the two finite domains is a single equality leaf. -/
@[expose] def EqualityLeaf : Prop :=
  ∀ (n : ℕ) (α : Type) (u v : Word n → α),
    Leaf 1 (fun x y => phase (u x = v y))

/-- A rectangle is a single equality leaf. -/
@[expose] def RectangleLeaf : Prop :=
  ∀ (n : ℕ) (a b : Word n → Prop),
    Leaf 1 (fun x y => phase (a x ∧ b y))

/-- A comparison of arbitrary real scores is a disjoint union of equality tests. -/
@[expose] def ComparisonLeaf : Prop :=
  ∀ (n : ℕ) (u v : Word n → ℝ),
    Leaf (n + 1) (fun x y => phase (u x ≥ v y))

end Gates
end WalshRank
end

/-! ## Cosets of binary subspaces -/

section
open Classical
namespace WalshRank.Gates

/-- Every binary affine subspace, written as a coset, uses a single test.
The empty set is already a rectangle. -/
@[expose] def AffineLeaf : Prop :=
  ∀ (n : ℕ) (H : Submodule (ZMod 2) (Word n × Word n)) (p : Word n × Word n),
    Leaf 1 (fun x y => phase ((x, y) - p ∈ H))

end WalshRank.Gates
end

/-! ## Quantitative bounds used in the circuit proof -/

section
open Classical
namespace WalshRank.Gates

/-- One level, including the error allowance for all children. -/
@[expose] def OneGate : Prop :=
  ∀ (n m L b : ℕ) (g : Fin m → Table n), 1 ≤ L → m ≤ 2^L →
    (∀ i, IsSign (g i)) → (∀ i, PRank (g i) (2^b) ((2 : ℝ) ^ (L+4))⁻¹) →
    PRank (gate g) (2 ^ (128 * L * (L+b+1))) (1/3)

/-- Use one shared hash with independent bucket choices for distinct labels. -/
@[expose] def HashLeaf : Prop :=
  ∀ (n L T t : ℕ) (f : Table n), 1 ≤ L → t ≤ 2^T → Leaf t f →
    PRank f (2 ^ (L + 2*T + 6)) ((2 : ℝ) ^ (L+4))⁻¹

/-- Probabilistic rank after unfolding a fan-in bounded formula. -/
@[expose] def RankBound : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∃ K : ℕ, 1 ≤ K ∧
    ∀ (n S t L T : ℕ) (f : Table n), 1 ≤ L → S ≤ 2^L → t ≤ 2^T →
      Computes S t d f →
      IsSign f ∧ PRank f (2^(K * L^(2*d-1) * (L+T))) (1/3)

end WalshRank.Gates
end

/-! ## Random subsets for one OR gate -/

section
open Classical
namespace WalshRank.Gates

/-- Some selected subset contains exactly one element of A. -/
@[expose] def hit {m L : ℕ} (s : Fin (32 * L) → Finset (Fin m)) (A : Finset (Fin m)) : Prop :=
  ∃ j, ((s j) ∩ A).card = 1

/-- One law on subset lists works for every fixed nonempty marked set. -/
@[expose] def Isolation : Prop :=
  ∀ m L : ℕ, 1 ≤ L → m ≤ 2^L →
    ∃ (Ω : Type) (_ : Fintype Ω) (p : Ω → ℝ) (s : Ω → Fin (32*L) → Finset (Fin m)),
      (∀ ω, 0 ≤ p ω) ∧ (∑ ω, p ω) = 1 ∧
      ∀ A : Finset (Fin m), A.Nonempty → (∑ ω, if hit (s ω) A then 0 else p ω) ≤ 1/8

/-- A rank-bounded evaluation on any subset list. -/
@[expose] def evaluate {n m L : ℕ} (s : Fin (32*L) → Finset (Fin m))
    (M : Fin m → CM n) : CM n :=
  Matrix.of fun x y => 2 * (∏ j, (1 - ∑ i ∈ s j, (1 - M i x y) / 2)) - 1

/-- The deterministic cost and correctness of the OR polynomial. -/
@[expose] def EvaluateGate : Prop :=
  ∀ (n m L b : ℕ) (s : Fin (32*L) → Finset (Fin m)) (M : Fin m → CM n),
    1 ≤ L → m ≤ 2^L → (∀ i, (M i).rank ≤ 2^b) →
    (evaluate s M).rank ≤ 2^(128 * L * (L+b+1)) ∧
    ∀ (g : Fin m → Table n) (x y : Word n), (∀ i, IsSign (g i)) →
      (∀ i, M i x y = (g i x y : ℂ)) →
      (let A := Finset.univ.filter fun i => g i x y = -1
       A.Nonempty → hit s A) →
      evaluate s M x y = (gate g x y : ℂ)

end WalshRank.Gates
end

/-! ## The matrix comparison -/

section
open Classical
namespace WalshRank

/-- Squared overlap inside the unit circle in the rank and edit exponents. -/
@[expose] def RectComparison : Prop :=
  ∀ (n : ℕ) (p q : ℝ) (X B : CM n), 1 ≤ n → 0 ≤ p → 0 ≤ q → p ^ 2 + q ^ 2 < 1 →
    X ≠ 0 → (changes X B : ℝ) ≤ (2 : ℝ) ^ ((1 + q) * n) →
    (B.rank : ℝ) ≤ (2 : ℝ) ^ (p * n) →
    cosSq X ≤ (2 : ℝ) ^ (1 - (n : ℝ) *
      (1 - Real.sqrt (1 - p ^ 2) * q - p * Real.sqrt (1 - q ^ 2)) / (4 * Real.sqrt 2))

end WalshRank
end
