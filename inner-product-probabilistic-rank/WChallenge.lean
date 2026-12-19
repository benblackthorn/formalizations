module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/- Adapted wire data from OpenAI Math (Apache-2.0), d8a83e95f. See PROVENANCE.md. -/

/-! # Data for the planar wire bound

The relation at a site records equality of all indices held there.
A finite collection of wires has one label at each end of each edge.
The tensor is one if the labels on every edge agree and zero otherwise.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor

/-- The local views of a global index, with separation and gluing. -/
structure Layout (S X : Type) where
  /-- Agreement of two assignments on the coordinates visible at a site. -/
  rel : S → X → X → Prop
  equivalence (s : S) : Equivalence (rel s)
  separate : ∀ {x y}, (∀ s, rel s x y) → x = y
  glue : ∀ (_ : X) (f : S → X), ∃ x, ∀ s, rel s x (f s)

section
variable {S X Y I K : Type}

namespace Layout

variable (L : Layout S X)

/-- A function depending only on the site `s`. -/
@[expose]
def At (s : S) (f : X → K) : Prop :=
  ∀ x y, L.rel s x y → f x = f y

end Layout

/-- Tensor product on a pair of index sets, evaluated by multiplying entries. -/
@[expose]
def tmul [Mul K] (T : X → K) (U : Y → K) : X × Y → K :=
  fun p => T p.1 * U p.2

/-- Tensor product of a finite family, indexed by one assignment per factor. -/
@[expose]
def tpi [Fintype I] {A : I → Type} [CommMonoid K]
    (T : ∀ i, A i → K) : (∀ i, A i) → K :=
  fun x => ∏ i, T i (x i)

/-- Tensor power with one independent index for each of the n factors. -/
abbrev tpow [CommMonoid K] (T : X → K) (n : ℕ) : (Fin n → X) → K :=
  tpi (fun _ => T)

open Classical

/-- Equality indicator for the two labels at the ends of a wire. -/
@[expose]
def wire (X K : Type) [Zero K] [One K] : X × X → K :=
  fun p => if p.1 = p.2 then 1 else 0

end

/-- The real Euclidean plane with two coordinates. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

variable {S X : Type}

/-- Format size in bits. For empty (or infinite) types this defaults to 0. -/
@[expose]
def bits (X : Type) : ℝ := Real.logb (2 : ℕ) (Nat.card X)

/-- A finite family of directed wires with finite nonempty alphabets. -/
structure Wires (S : Type) where
  /-- The type of edges in this family. -/
  E : Type
  [finE : Fintype E]
  /-- The site holding the first label on an edge. -/
  src : E → S
  /-- The site holding the second label on an edge. -/
  dst : E → S
  /-- The type of labels carried by each edge. -/
  alphabet : E → Type
  [finA : ∀ i, Fintype (alphabet i)]
  [nonempty : ∀ i, Nonempty (alphabet i)]

attribute [instance] Wires.finE Wires.finA Wires.nonempty

namespace Wires

variable (W : Wires S)

/-- Assignments of a pair of endpoint labels to every wire. -/
abbrev Index := ∀ i, W.alphabet i × W.alphabet i

/-- Indicator that the two endpoint labels agree on each wire. -/
@[expose]
def tensor (K : Type) [CommSemiring K] : W.Index → K :=
  tpi fun i => wire (W.alphabet i) K

/-- Sum of edge lengths weighted by the base-two logarithms of alphabet sizes. -/
@[expose]
def cost [Dist S] : ℝ :=
  ∑ i, dist (W.src i) (W.dst i) * bits (W.alphabet i)

end Wires

end OAI.NumberTheory.Transcendence.Tensor

end
end

/-! # Definitions for the Walsh correlation estimates

The sections share one elaboration context. This keeps the names of
auxiliary proofs, including proofs implicit in numerals, consistent across
the standalone statements and the solution. -/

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

/-- Tolerant rigidity on the complement of the exceptional entries. -/
@[expose] def Rigidity : Prop :=
  ∀ (n : ℕ) (A : ℝ) (B : CM n), 16 ≤ A → A ≤ n →
    Sparse (entries fun x y => 1 / 2 < ‖B x y - (walsh x y : ℂ)‖) A n →
    (2 : ℝ) ^ cutoff n A < (B.rank : ℝ)

/-- The logarithmic rank parameter. -/
@[expose] def logSize (r : ℕ) : ℝ := Real.logb 2 (2 * (r : ℝ))

/-- A bound at all positive ranks, without a prefactor below the stated cutoff. -/
@[expose] def Correlation : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (n r : ℕ) (f : Table n), 1 ≤ n → 1 ≤ r → IsSign f →
    PRank f r (1 / 3) →
    |corr f| ≤ 2 * (2 : ℝ) ^ (-c * n / logSize r ^ 2) ∧
    (logSize r ≤ c * Real.sqrt n → |corr f| ≤ (2 : ℝ) ^ (-c * n / logSize r ^ 2))

end WalshRank
end

/-! ## The finite reductions in the correlation theorem -/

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

/-- Half the length of the closed tour a,b,c,d,a. -/
@[expose] def halfTour (a b c d : Plane) : ℝ :=
  (dist a b + dist b c + dist c d + dist d a) / 2

/-- Two additional copies of a common label and a wire between the original sites.
All six labels are functions of the indices at their own sites. -/
@[expose] def Copy : Prop :=
  ∀ (X I : Type) [Finite X] [Fintype I] [Nonempty I]
    (L : Layout Plane X) (T : X → ℂ) (P : ℝ) (a b c d : Plane)
    (i j v u g h : X → I),
    L.At a i → L.At b j → L.At a v → L.At b u → L.At c g → L.At d h →
    (∀ x, T x ≠ 0 → i x = j x) → Cost L.rel T P →
    Cost L.rel (fun x => T x * (if v x = u x ∧ g x = i x ∧ h x = i x then 1 else 0))
      (P + halfTour a b c d * bits I)

/-- The four corners and two middle sites. The middle pair carries two wires. -/
@[expose] def corners (s : ℝ) (A : Type) : View (Stage A) :=
  fun z x y =>
    (((z = top s → x.1.1.1 = y.1.1.1) ∧ (z = bot s → x.1.1.2 = y.1.1.2)) ∧
      ((z = top (-s) → x.1.2.1 = y.1.2.1) ∧ (z = bot (-s) → x.1.2.2 = y.1.2.2))) ∧
    ((z = cent → x.2.1 = y.2.1) ∧ (z = 0 → x.2.2 = y.2.2))

/-- Cost upper bound in terms of the ordinary matrix rank. -/
@[expose] def RankCost : Prop :=
  ∀ (n : ℕ) (M : CM n) (s x ρ : ℝ), 0 < s → 0 ≤ x → x ≤ s → 0 ≤ ρ →
    (M.rank : ℝ) ≤ (2 : ℝ) ^ ρ →
    Cost (corners s (Word n)) (charged M) ((3 + Real.sqrt (1+x^2)) * n + (s-x)*ρ)

/-- Cost upper bound in terms of the number of nonzero entries. -/
@[expose] def SparseCost : Prop :=
  ∀ (n : ℕ) (M : CM n) (s y ρ : ℝ), 0 < s → 0 ≤ y → y ≤ 1 → 0 ≤ ρ →
    (entries (fun x y => M x y ≠ 0) : ℝ) ≤ (2 : ℝ) ^ ρ →
    Cost (corners s (Word n)) (charged M)
      ((2 + y + Real.sqrt (s^2+y^2)) * n + (1-y)*ρ)

/-- The normalized squared overlap is small whenever the rectangle is cheap. -/
@[expose] def ChargedTest : Prop :=
  ∀ (n : ℕ) (X : CM n) (s P : ℝ), 1 ≤ n → X ≠ 0 → 0 < s →
    Cost (corners s (Word n)) (charged X) P →
      cosSq X ≤ (2 : ℝ) ^ ((P - (3 + Real.sqrt (1+s^2)) * n) / (1+s))

/-- No such decompositions exist for all sufficiently large r and every m ≥ r.
The price saving and the decay per exceptional cell are fixed across the family. -/
@[expose] def GridBound : Prop :=
  ∀ (W : Wires Plane) (C a g : ℝ), 0 < C → 0 < a → 0 < g →
    ¬ ∃ r₀ : ℕ, ∀ r m : ℕ, r₀ ≤ r → r ≤ m →
      ∃ (H I : Type) (_ : Fintype H) (_ : Nonempty H) (_ : Fintype I) (_ : Nonempty I)
        (Z : I → (H → W.Index) → ℂ) (P : I → ℝ) (b : I → ℕ),
        Fintype.card H = r * m ∧ bits I ≤ (r : ℝ)^2 ∧
        (∀ i, Cost (fun z x y => ∀ j, wireView W z (x j) (y j)) (Z i) (P i)) ∧
        (∀ x, ∑ i, Z i x = ∏ j, W.tensor ℂ (x j)) ∧
        (∀ i, P i ≤ (W.cost - g)*r*m + C*m/r*b i) ∧
        (∀ i x, ‖Z i x‖ ≤ (2 : ℝ) ^ (C*r*m - a*m*b i))

/-- The energy of a two-variable coefficient array. -/
@[expose] def mass2 {A : Type} [Fintype A] (f : PhaseMat A) : ℝ :=
  ∑ i, ∑ j, ‖f i j‖^2

/-- A finite empirical average achieves the squared-error bound, with replacement. -/
@[expose] def SampleMean : Prop :=
  ∀ (A Ω : Type) [Fintype A] [Fintype Ω] [Nonempty Ω]
    (X : Ω → PhaseMat A) (Y : PhaseMat A) (B : ℝ),
    (∀ x y, (∑ i, X i x y) / (Fintype.card Ω : ℂ) = Y x y) →
    (∀ i, mass2 (X i) ≤ B) → ∀ q : ℕ, 0 < q →
    ∃ r : Fin q → Ω, mass2 ((q : ℂ)⁻¹ • (∑ i, X (r i)) - Y) ≤ B / q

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

/-- Uniform correlation bound for the sign and the bit, with separate weights. -/
@[expose] def Weighted (f : Table n) (B : ℝ) : Prop :=
  ∀ (a b : Word n → ℝ), (∀ x, |a x| ≤ 1) → (∀ y, |b y| ≤ 1) →
    |corr (fun x y => a x * b y * f x y)| ≤ B ∧
    |corr (fun x y => a x * b y * ((1 - f x y) / 2))| ≤ B

/-- The exponent uses the logarithm of t only at the leaves. -/
@[expose] def CircuitBound : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ c : ℝ, 0 < c ∧
    ∀ (n S t : ℕ) (f : Table n), 1 ≤ n → 1 ≤ S → 1 ≤ t →
      Computes S t d f →
      Weighted f (2 * (2 : ℝ) ^ (-c * n / (logSize S ^ (4*d - 2) * logSize (S*t) ^ 2)))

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

/-! ## Cosets and the use of conjunction in the circuit model -/

section
open Classical
namespace WalshRank.Gates

/-- Every binary affine subspace, written as a coset, uses a single test.
The empty set is already a rectangle. -/
@[expose] def AffineLeaf : Prop :=
  ∀ (n : ℕ) (H : Submodule (ZMod 2) (Word n × Word n)) (p : Word n × Word n),
    Leaf 1 (fun x y => phase ((x, y) - p ∈ H))

/-- Conjunction of sign outputs costs one level, with no extra fan-in. -/
@[expose] def AndClosure : Prop :=
  ∀ (n S t d m : ℕ) (g : Fin m → Table n), m ≤ S →
    (∀ i, Computes S t d (g i)) →
    Computes S t (d+1) (fun x y => phase (∀ i, g i x y = -1))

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

/-- The two separate bounded weights and the bit output have no additional cost. -/
@[expose] def Weights : Prop :=
  ∀ (n r : ℕ) (B : ℝ),
    (∀ f : Table n, IsSign f → PRank f r (1/3) → |corr f| ≤ B) →
    1 ≤ r → ∀ f : Table n, IsSign f → PRank f r (1/3) → Weighted f B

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

/-! ## The matrix comparison and the consequences for Boolean functions -/

section
open Classical
namespace WalshRank

/-- The Walsh sign as a complex matrix. -/
@[expose] def walshMatrix (n : ℕ) : CM n := Matrix.of fun x y => (walsh x y : ℂ)

/-- Squared overlap inside the unit circle in the rank and edit exponents. -/
@[expose] def RectComparison : Prop :=
  ∀ (n : ℕ) (p q : ℝ) (X B : CM n), 1 ≤ n → 0 ≤ p → 0 ≤ q → p ^ 2 + q ^ 2 < 1 →
    X ≠ 0 → (changes X B : ℝ) ≤ (2 : ℝ) ^ ((1 + q) * n) →
    (B.rank : ℝ) ≤ (2 : ℝ) ^ (p * n) →
    cosSq X ≤ (2 : ℝ) ^ (1 - (n : ℝ) *
      (1 - Real.sqrt (1 - p ^ 2) * q - p * Real.sqrt (1 - q ^ 2)) / (4 * Real.sqrt 2))

/-- Uniform fraction of entries where a sign prediction agrees with the Walsh matrix. -/
@[expose] def hitRate {n : ℕ} (f : Table n) : ℝ :=
  (∑ x, ∑ y, if f x y = walsh x y then (1 : ℝ) else 0) / (2 : ℝ) ^ (2 * n)

/-- The agreement probability of a sign predictor is determined by its correlation. -/
@[expose] def Agreement : Prop :=
  ∀ (n : ℕ) (f : Table n), IsSign f → hitRate f = (1 + corr f) / 2

/-- An arbitrarily small rescaling can change every entry of the Walsh matrix. -/
@[expose] def Nearby : Prop :=
  ∀ (n : ℕ) (δ : ℝ), 0 < δ →
    let B := ((1 - δ : ℝ) : ℂ) • walshMatrix n
    (∀ x y, B x y ≠ walshMatrix n x y) ∧
      energy (B - walshMatrix n) = δ ^ 2 * (2 : ℝ) ^ (2 * n)

/-- The rank and edit exponents strictly inside the quarter circle give positive decay. -/
@[expose] def PositiveMargin : Prop :=
  ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → p ^ 2 + q ^ 2 < 1 →
    0 < (1 - Real.sqrt (1 - p ^ 2) * q - p * Real.sqrt (1 - q ^ 2)) / (4 * Real.sqrt 2)

/-- A polynomial rank bound gives a uniform accuracy estimate, with the degree explicit. -/
@[expose] def PolynomialPrediction : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (n r C : ℕ) (f : Table n), 1 ≤ n → 1 ≤ r → r ≤ n ^ C →
      IsSign f → PRank f r (1 / 3) →
        |hitRate f - 1 / 2| ≤ (2 : ℝ) ^ (-c * n / (((C : ℝ) + 1) * logSize n) ^ 2)

/-- Rates for t = 1, and for polynomial fan-in with at most n + 2 tests per leaf. -/
@[expose] def CircuitRates : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ c : ℝ, 0 < c ∧
    ∀ (n S t : ℕ) (f : Table n), 1 ≤ n → 1 ≤ S → 1 ≤ t → Gates.Computes S t d f →
      (t = 1 → Gates.Weighted f (2 * (2 : ℝ) ^ (-c * n / logSize S ^ (4*d)))) ∧
      ∀ C : ℕ, S ≤ n ^ C → t ≤ n + 2 →
        Gates.Weighted f (2 * (2 : ℝ) ^ (-c * n / (((C : ℝ) + 3) * logSize n) ^ (4*d)))

end WalshRank
end

/-! ## Sampling matrices on a probability space -/

section
open Classical
namespace WalshRank

/-- On a sample space in `Type`, measurable entry errors suffice for finite reduction. -/
@[expose] def FiniteLaw : Prop :=
  ∀ (n r : ℕ) (f : Table n) (ε : ℝ) (Ω : Type) [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (M : Ω → CM n), MeasureTheory.IsProbabilityMeasure μ →
    (∀ ω, (M ω).rank ≤ r) →
    (∀ x y, MeasurableSet {ω | M ω x y ≠ (f x y : ℂ)}) →
    (∀ x y, μ.real {ω | M ω x y ≠ (f x y : ℂ)} ≤ ε) → PRank f r ε

end WalshRank
end

namespace WalshRank.Verified

/-- Section 1. Measurable errors permit a finite law. -/
theorem law : FiniteLaw := by sorry

/-- Theorem 1.1. Correlation with inner product. -/
theorem correlation : Correlation := by sorry

/-- Section 1. Accuracy and correlation. -/
theorem agreement : Agreement := by sorry

/-- Section 1. Polynomial rank. -/
theorem advantage : PolynomialPrediction := by sorry

/-- Section 1. Cosine of a sign matrix. -/
theorem sign : SignOverlap := by sorry

/-- Theorem 1.2. Cosine after arbitrary sparse edits. -/
theorem overlap : OverlapBound := by sorry

/-- Corollary 1.3. Rigidity with entrywise tolerance. -/
theorem rigidity : Rigidity := by sorry

/-- Section 1. A small rescaling changes every entry. -/
theorem nearby : Nearby := by sorry

/-- Lemma 1.4. Pointwise error reduction. -/
theorem amplify : Amplify := by sorry

/-- Section 1. Choose one prediction with few disagreements. -/
theorem fix : FixCoins := by sorry

/-- Lemma 2.1. Copy labels and create one matching pair. -/
theorem copy : Bridge.Copy := by sorry

/-- Theorem 2.2. Bound the cosine using the matched rectangle. -/
theorem angle : Bridge.ChargedTest := by sorry

/-- Section 2. Cost from the rank. -/
theorem rankcost : Bridge.RankCost := by sorry

/-- Section 2. Cost from the support. -/
theorem sparsecost : Bridge.SparseCost := by sorry

/-- Theorem 2.3. Cosine bound inside the quarter circle. -/
theorem comparison : RectComparison := by sorry

/-- Section 2. Strict gap inside the circle. -/
theorem margin : PositiveMargin := by sorry

/-- Lemma 3.1. No such expansion for all large r and every m ≥ r. -/
theorem grid : Bridge.GridBound := by sorry

/-- Section 3. A finite sample close to the mean. -/
theorem sampling : Bridge.SampleMean := by sorry

/-- Theorem 4.1. Predict the product with a single error budget. -/
theorem product : ProductRank := by sorry

/-- Theorem 4.2. Weighted prediction using the two sums of labels. -/
theorem sums : SumTest := by sorry

/-- Section 5. Conjunction via negation. -/
theorem conjunction : Gates.AndClosure := by sorry

/-- Theorem 5.1. Weighted sign and bit outputs. -/
theorem circuits : Gates.CircuitBound := by sorry

/-- Corollary 5.2. One equality test. -/
theorem equality : Gates.EqualityLeaf := by sorry

/-- Corollary 5.2. One test per rectangle. -/
theorem rectangle : Gates.RectangleLeaf := by sorry

/-- Corollary 5.2. One test per affine subspace. -/
theorem affine : Gates.AffineLeaf := by sorry

/-- Corollary 5.2. Real comparisons use at most `n + 1` equality tests. -/
theorem order : Gates.ComparisonLeaf := by sorry

/-- Section 5. Special cases of the circuit bound. -/
theorem rates : CircuitRates := by sorry

/-- Section 5. Hashing a leaf. -/
theorem hash : Gates.HashLeaf := by sorry

/-- Section 5. Simulating a disjunction. -/
theorem gate : Gates.OneGate := by sorry

/-- Section 5. Probabilistic rank of the circuit. -/
theorem rank : Gates.RankBound := by sorry

/-- Section 5. Real weights and bit outputs. -/
theorem weights : Gates.Weights := by sorry

/-- Section 5. Isolating one accepting child. -/
theorem isolation : Gates.Isolation := by sorry

/-- Section 5. Rank and correctness of the polynomial. -/
theorem evaluate : Gates.EvaluateGate := by sorry

end WalshRank.Verified
