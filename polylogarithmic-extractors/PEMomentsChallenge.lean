module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Rank estimates and the comparison of counts

The rank estimates concern signs under product laws. In the cell experiment the moments are
factorial moments. In the report experiment the signed comparison uses the actual seed
probabilities, including at the last bit.

The propositions in `PolylogExtractors.Paper` give the full statements.
The final declarations use the same names and types as their proofs in `PEProofs`.
-/

public section
noncomputable section

/- Lean can reuse the proof attached to a numeral under the name of its
first occurrence. Use the same names in every selection of the statements. -/
namespace PolylogExtractors.Numerals

scoped instance twoBits : NeZero (2 : ℕ) := inferInstance
scoped instance two : Nat.AtLeastTwo 2 := inferInstance
scoped instance four : Nat.AtLeastTwo 4 := inferInstance
scoped instance hundred : Nat.AtLeastTwo 100 := inferInstance

end PolylogExtractors.Numerals

open scoped PolylogExtractors.Numerals

namespace PolylogExtractors
open Classical

/-- A string of bits, with pointwise addition. -/
abbrev Word (n : ℕ) := Fin n → ZMod 2

/-- The cap and normalization for an arbitrary finite source. -/
@[expose] def Source {X : Type} [Fintype X] (p : X → ℝ) (k : ℕ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ (∑ x, p x) = 1 ∧ ∀ x, p x ≤ 1 / (2 : ℝ) ^ k

/-- Binary logarithm with the dimension offset from Section 1. -/
@[expose] def scale (n : ℕ) := 20 + Nat.clog 2 (2*n)

/-- A sign, with the event represented by the value one. -/
@[expose] def sign (p : Prop) : ℝ := if p then 1 else -1

/-- An input pair is assigned signed mass p x · q y · w x y.
    This is half the ℓ¹ difference obtained by replacing just the last
    output by fresh uniform bits while retaining the specified data. -/
@[expose] def distance {X Y R : Type} [Fintype X] [Fintype Y] [Fintype R]
    {m : ℕ} (p : X → ℝ) (q : Y → ℝ) (w : X → Y → ℝ)
    (keep : X → Y → R) (out : X → Y → Word m) : ℝ :=
  (∑ r, ∑ z : Word m, |∑ x, ∑ y,
       if keep x y = r then p x * q y * w x y *
         ((if out x y = z then 1 else 0) - 1 / (2 : ℝ)^m)
       else 0|) / 2

/-- The bit records whether the two inputs are added before evaluation. -/
abbrev Mode := Bool

/-- Access to both arguments. -/
@[match_pattern] abbrev Mode.pair : Mode := false

/-- Access only to the coordinatewise sum. -/
@[match_pattern] abbrev Mode.sum : Mode := true

/-- Little-endian integer value of a word. -/
@[expose] def number {n : ℕ} (x : Word n) : ℕ := ∑ i, (x i).val * 2 ^ i.val

/-- A positive part over real numbers. -/
@[expose] def pos (x : ℝ) : ℝ := max x 0

/-- The dimension, two min-entropy bounds and observation parameters. -/
structure Context where
  /-- Input length per source. -/
  n : ℕ
  /-- First entropy. -/
  k₁ : ℕ
  /-- Second entropy. -/
  k₂ : ℕ
  /-- Number of observed bits. -/
  u : ℕ
  /-- Rank exponent for each level sign. -/
  ρ : ℕ

namespace Context

/-- Smaller entropy bound. -/
@[expose] def small (p : Context) := min p.k₁ p.k₂

/-- Entropy in the two problems before a joint observation. -/
@[expose] def available (p : Context) (mode : Mode) :=
  bif mode then p.k₁ else p.k₁+p.k₂

/-- Number of output bits at additional loss r. -/
@[expose] def length (p : Context) (mode : Mode) (r : ℕ) :=
  p.available mode - (p.u+r)

end Context

end PolylogExtractors

namespace PolylogExtractors
open Classical

/-- Separate changes, with neither linearity nor injectivity required. -/
abbrev Changes (n t : ℕ) := Fin t → Word n → Word n

/-- Numerical parameters shared by the two disclosure problems. -/
structure ListCase where
  /-- Input length. -/
  n : ℕ
  /-- Common min-entropy threshold k₀ before the observation. -/
  k : ℕ
  /-- Desired error exponent. -/
  b : ℕ
  /-- Number of other evaluations. -/
  t : ℕ
  /-- Width u of the joint observation. -/
  obs : ℕ := 0
  /-- Log rank bound on each observation level sign. -/
  ρ : ℕ := 0

namespace ListCase

/-- Effective entropy k₀ − u for the length and rounding formulas. -/
@[expose] def effective (v : ListCase) := v.k - v.obs

/-- Base integer length. -/
@[expose] def m (v : ListCase) := (v.effective + 2 - 2*v.b) / (v.t+1)

/-- Slack at the first longer output. -/
@[expose] def slack (v : ListCase) :=
  (v.t+1)*(v.m+1) - (v.effective+3-2*v.b)

/-- Target error. -/
@[expose] def eps (v : ListCase) : ℝ := 1 / (2:ℝ)^v.b

/-- The change in the allowed fraction above 1 minus the error. -/
@[expose] def increment (v : ListCase) : ℝ := (1-v.eps)/v.t

/-- The output fraction minimizing the cost of one additional bit. -/
@[expose] def preferred (v : ListCase) := 1-v.eps + v.increment

/-- The dimensionless quantity tested against the two constants. -/
@[expose] def ratio (v : ListCase) : ℝ :=
  v.eps * 2^v.slack * v.preferred^(v.t+1) / v.increment

/-- Sufficient condition for an extra output bit. -/
@[expose] def second (v : ListCase) : Prop :=
  v.increment ≤ v.eps ∧ v.ratio ≤ 4/9

end ListCase

namespace Disclosure

/-- Dimension passed to the sum construction. -/
@[expose] def ambient (b : Mode) (n : ℕ) := bif b then n else n+n

end Disclosure

/-- The sign of the binary scalar product. -/
@[expose] def phase {n : ℕ} (x y : Word n) : ℝ :=
  sign ((∑ i, x i * y i) = 0)

/-- Bounded real weights on one input. -/
@[expose] def Weight {X : Type} (u : X → ℝ) : Prop := ∀ x, |u x| ≤ 1

/-- Pushing a finite law through a label. -/
@[expose] def marginalLaw {X Y : Type} [Fintype X] (p : X → ℝ) (f : X → Y) (y : Y) :=
  ∑ x, if f x = y then p x else 0

/-- Every translate of a subspace of codimension j has mass at most 2^(-αj).
    The real power of its relative cardinality is the same expression. -/
@[expose] def Spread {X : Type} [Fintype X] {m : ℕ}
    (p : X → ℝ) (a : X → Word m) (α : ℝ) : Prop :=
  ∀ (H : AddSubgroup (Word m)) (w : Word m),
    (∑ x, if a x - w ∈ H then p x else 0) ≤
    ((Nat.card H : ℝ) / (2:ℝ)^m) ^ α

/-- Uniform mass on binary words. -/
@[expose] def fair (n : ℕ) : Word n → ℝ := fun _ => 1 / (2 : ℝ)^n

/-- Linear strong seeded extraction with the entire uniform seed retained. -/
@[expose] def Strong {n s l : ℕ} (E : Word s → Word n → Word l) (k u : ℕ) : Prop :=
  (∀ r x y, E r (x+y) = E r x + E r y) ∧
  ∀ p : Word n → ℝ, Source p k →
    distance (fair s) p (fun _ _ => 1) (fun r _ => r) E ≤ 1/(2:ℝ)^u

/-- The word for one separately substituted argument. -/
@[expose] def changed {n r : ℕ} (f g : Changes n r) (x y : Word n) (i : Fin r) :=
  f i x + g i y

/-- Predicate that no competing argument equals the distinguished argument. -/
@[expose] def distinct {n r : ℕ} (f g : Changes n r) (x y : Word n) : Prop :=
  ∀ i, changed f g x y i ≠ x+y

/-- A list of shortened words in the given order. -/
@[expose] def other {n d r : ℕ} (G : Word n → Word d)
    (f g : Changes n r) (x y : Word n) : Fin r → Word d :=
  fun i => G (changed f g x y i)

/-- Seed parameters. -/
structure Seed where
  /-- Input length. -/
  n : ℕ
  /-- Entropy on each input. -/
  k : ℕ
  /-- Error exponent. -/
  a : ℕ
  /-- Output length. -/
  d : ℕ
  /-- Maximum number of separate changes. -/
  R : ℕ
  /-- Maximum log rank of the sign. -/
  ρ : ℕ

/-- Uniform average, including all cells of zero count. -/
@[expose] def avg {X : Type} [Fintype X] (f : X → ℝ) : ℝ :=
  (∑ x, f x) / (Fintype.card X : ℝ)

namespace ListCase

/-- Read a natural number in binary, least significant coordinate first. -/
@[expose] def unpack (d x : ℕ) : Word d := fun i => ↑(x / 2^i.val)

end ListCase

end PolylogExtractors

namespace PolylogExtractors.Lift
open Classical
variable {X Y : Type} [Fintype X] [Fintype Y]

/-- Only the mass of the errors is charged. The approximating matrix is
chosen after the two independent laws. -/
@[expose] def Fits (F : X → Y → ℝ) (H L : ℕ) : Prop :=
  ∀ (μ : X → ℝ) (ν : Y → ℝ), Source μ 0 → Source ν 0 →
  ∃ B : Matrix X Y ℂ, B.rank ≤ 2 ^ L ∧
    (∑ x, μ x * ∑ y, ν y * (if B x y = (F x y : ℂ) then 0 else (1:ℝ))) ≤ 1/(2:ℝ)^H

/-- A bounded table with a linear rank cost at each required precision. -/
@[expose] def Profile (F : X → Y → ℝ) (h L : ℕ) : Prop :=
  (∀ x y, |F x y| ≤ 1) ∧ ∀ H : ℕ, h ≤ H → Fits F H (L*H)

end PolylogExtractors.Lift

namespace PolylogExtractors
open Classical

/-- At each integer precision the approximating matrix may differ.
    Disagreement is measured in the product input law. -/
@[expose] def WalshApproximation {X Y : Type} [Fintype X] [Fintype Y]
    (μ : X → ℝ) (ν : Y → ℝ) (F : X → Y → ℝ) (D s : ℝ) : Prop :=
  ∀ k : ℕ, s ≤ k → ∃ M : Matrix X Y ℂ,
    (M.rank : ℝ) ≤ (2:ℝ) ^ (D*k) ∧
    (∑ x, ∑ y, if M x y = (F x y : ℂ) then 0 else μ x * ν y) ≤ 1/(2:ℝ)^k

end PolylogExtractors

namespace PolylogExtractors.JointChanges

/-- The numerical last-bit estimate for an integer count on each trial.
The statistic U is centered using the actual seed weights. -/
@[expose] def LastBit : Prop :=
  ∀ {Y S C : Type} [Fintype Y] [Nonempty Y] [Fintype S] [Nonempty S]
    [Fintype C] [Nonempty C] (B b : ℕ), 1 ≤ b → 20+b ≤ B →
    let δ : ℝ := 1/2^(100*B)
    let τ : ℝ := 1/2^(10*B)
    let ε : ℝ := 1/2^b
    ∀ (lam : ℝ) (v : Y → ℝ) (mark : S → ℝ) (U : Y × S × C → ℝ)
      (Z : Y × S × C → ℤ),
      (1-δ)*2^(2*b-2) ≤ lam → lam ≤ 2^(2*b-2) →
      (∀ y, 0 ≤ v y) → avg v = 1 →
      (∀ s, |mark s| = 1) → avg mark = 0 →
      (∀ Q : Y → S → ℝ, (∀ y s, |Q y s| ≤ 1) →
        |avg (fun z : Y × S × C =>
          Q z.1 z.2.1 * Real.sqrt (lam * v z.1) * U z)| ≤ δ) →
      (∀ Q : Y → S → ℝ, (∀ y s, 0 ≤ Q y s ∧ Q y s ≤ 1) →
        avg (fun z : Y × S × C => Q z.1 z.2.1 * U z ^ 2) ≤
        avg (fun z : Y × S × C => Q z.1 z.2.1 * (1 + τ * mark z.2.1)) + 100*δ) →
      avg (fun z : Y × S × C => |(Z z : ℝ) -
        ((1 + τ * mark z.2.1)*(lam*v z.1) + Real.sqrt (lam*v z.1)*U z)|) ≤ 100*lam*δ →
      avg (fun z : Y × S × C => |Real.sqrt (lam*v z.1) * U z / lam +
        τ * mark z.2.1 * v z.1|) + 200*δ ≤ 2*ε

end PolylogExtractors.JointChanges

namespace PolylogExtractors
open Classical Finset

/-- A distribution of complex matrices. Every matrix obeys the rank bound,
and at each entry the failure probability is at most ε. -/
@[expose] def EntryRank {U V : Type} (F : U → V → ℝ) (r : ℕ) (ε : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (p : Ω → ℝ) (M : Ω → Matrix U V ℂ),
    (∀ ω, 0 ≤ p ω) ∧ (∑ ω, p ω) = 1 ∧ (∀ ω, (M ω).rank ≤ r) ∧
    ∀ x y, (∑ ω, if M ω x y = (F x y : ℂ) then 0 else p ω) ≤ ε

/-- Log rank at the specified accuracy, rather than accuracy one third. -/
@[expose] def LevelTest {X Y : Type} (F : X → Y → ℝ) (ρ z : ℕ) : Prop :=
  (∀ x y, F x y = 1 ∨ F x y = -1) ∧
  EntryRank F (2^((ρ+1)*z)) (1/(2:ℝ)^z)

/-- Each observation value can use its own predictor. -/
@[expose] def Observed {X Y : Type} {u : ℕ} (A : X → Y → Word u) (ρ : ℕ) : Prop :=
  ∀ i, LevelTest (fun x y => sign (A x y = i)) ρ (u+4)

/-- The number of factors and the accuracies of the individual signs
are independent of the actual number of changed evaluations. -/
@[expose] def ProductTest {X Y : Type} (F : X → Y → ℝ) (ρ P T : ℕ) : Prop :=
  ∃ p : ℕ, p ≤ T ∧ ∃ g : Fin p → X → Y → ℝ,
    (∀ i, ∃ z, 4 ≤ z ∧ z ≤ P ∧ LevelTest (g i) ρ z) ∧
    ∀ x y, F x y = ∏ i, g i x y

/-- The two signed measures keep the opposite input and all changed
evaluations, restricted to the event that no argument equals the first. -/
@[expose] def Seed.joint (p : Seed) (G : Word p.n → Word p.d) : Prop :=
  ∀ (μ ν : Word p.n → ℝ), Source μ p.k → Source ν p.k →
  ∀ r : ℕ, r ≤ p.R → ∀ (f g : Changes p.n r)
    (F : Word p.n → Word p.n → ℝ) (ω : Word p.n → ℝ),
    ProductTest F p.ρ (scale p.n + p.a + p.d) (p.R+1) → Weight ω →
    let w := fun x y => if distinct f g x y then F x y else 0
    let out := fun x y => G (x+y)
    distance μ ν (fun x y => w x y * ω x)
      (fun x y => (y,other G f g x y)) out ≤ 1/(2:ℝ)^p.a ∧
    distance μ ν (fun x y => w x y * ω y)
      (fun x y => (x,other G f g x y)) out ≤ 1/(2:ℝ)^p.a

/-- Lemma 4.1. Only the second label has to satisfy the coset bounds. -/
@[expose] def OneSlope : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (X Y : Type) [Fintype X] [Fintype Y] (m h : ℕ) (L α D s : ℝ)
      (μ : X → ℝ) (ν : Y → ℝ) (a : X → Word m) (b : Y → Word m)
      (F : X → Y → ℝ),
      0 < L → 0 < α → α ≤ 1 → 1 ≤ D → 1 ≤ s → s ≤ h →
      Source μ 0 → Source ν 0 →
      (∀ x, marginalLaw μ a x ≤ 1/(2:ℝ)^L) → Spread ν b α →
      (∀ x y, |F x y| ≤ 1) → WalshApproximation μ ν F D s →
      C*h*D^2 / α * Real.logb 2 (2*m/L) ≤ L →
      |∑ x, ∑ y, μ x * ν y * F x y * phase (a x) (b y)| ≤ 1/(2:ℝ)^h

end PolylogExtractors

namespace PolylogExtractors
open Classical

/-- Parameters for Theorem 1.2 and the experiment of Section 9. -/
structure CellCase extends Context where
  /-- Output loss in addition to the observation. -/
  r : ℕ
  /-- Number of factorial moments. -/
  H : ℕ

namespace CellCase

/-- Precision exponent L. -/
@[expose] def precision (p : CellCase) := 128 * p.H * (scale p.n + p.u + p.r)

/-- Number of disclosed support bits. -/
@[expose] def disclosed (p : CellCase) (m : Mode) := bif m then p.k₂ else 0

/-- The row index T is constant for a pair and is the full second
support index for a sum. -/
@[expose] def tag (p : CellCase) : (mode : Mode) → Word p.k₂ → Word (p.disclosed mode)
  | .pair, _ => 0
  | .sum, y => y

/-- The allowed arguments of a weight, including the observation index. -/
abbrev Row (p : CellCase) (mode : Mode) := Word (p.disclosed mode) × Word p.u

/-- Uniform sampling includes empty observation classes and empty cells.
For sums we use the original output coordinates, permuted bijectively
in Section 9 at each fixed value of the disclosed input. -/
abbrev Trial (p : CellCase) (mode : Mode) := p.Row mode × Word (p.length mode p.r)

end CellCase

namespace CellTable
variable {p : CellCase} {mode : Mode} {d : ℕ}

/-- The mean uses the original conditional law at T, independent of the
chosen output. The denominator is the number of pairs at that T. -/
@[expose] def target (p : CellCase) (mode : Mode) (A : Word p.k₁ → Word p.k₂ → Word p.u)
    (z : p.Trial mode) : ℝ :=
  (2:ℝ)^(p.u+p.r) * Nat.card {w : Word p.k₁ × Word p.k₂ //
    p.tag mode w.2 = z.1.1 ∧ A w.1 w.2 = z.1.2} / (2:ℝ)^(p.available mode)

end CellTable

end PolylogExtractors

namespace PolylogExtractors.JointChanges
open Classical Finset

/-- A report problem, its input convention and a seed length factor. -/
structure Plan where
  /-- Source, observation, accuracy and list parameters shared by both modes. -/
  v : ListCase
  /-- Whether the extractor sees the two inputs separately or only their sum. -/
  mode : Mode
  /-- Multiplier setting the parsed seed length from B and J. -/
  C₁ : ℕ

namespace Plan

/-- Dimension of the argument after encoding the pair or taking its sum. -/
abbrev n (p : Plan) := Disclosure.ambient p.mode p.v.n

/-- Min-entropy required of each input. -/
abbrev k (p : Plan) := p.v.k

/-- Negative binary logarithm of the permitted error. -/
abbrev b (p : Plan) := p.v.b

/-- Number of changed evaluations. -/
abbrev t (p : Plan) := p.v.t

/-- Number of bits in the observation. -/
abbrev obs (p : Plan) := p.v.obs

/-- Rank parameter for the observation. -/
abbrev ρ (p : Plan) := p.v.ρ

/-- Output length before the possible extra bit. -/
abbrev m (p : Plan) := p.v.m

/-- Combined cost of precision, observation width and input scale. -/
@[expose] def B (p : Plan) := scale p.n + p.b + p.obs

/-- Logarithmic factor for the ratio of output length to this cost. -/
@[expose] def J (p : Plan) := 1 + Nat.clog 2 (2 + (p.m+p.B-1)/p.B)

/-- Number of seed bits. -/
@[expose] def d (p : Plan) := p.C₁ * p.B * p.J

/-- Round the optimum share up to the next integer, saturating at all names.
The subtraction uses that 2^b divides 2^d. -/
@[expose] def keep (p : Plan) : ℕ :=
  2^p.d - (2^(p.d-p.b) - ((2^p.d-2^(p.d-p.b))/p.t + 1))

end Plan

end PolylogExtractors.JointChanges

namespace PolylogExtractors.JointCells
open Classical

/-- An observation on the two support indices. -/
abbrev Obs (p : CellCase) := Word p.k₁ → Word p.k₂ → Word p.u

/-- Average cell size before conditioning on the observation. -/
abbrev load (p : CellCase) : ℝ := 2^p.r

/-- Tolerance for the factorial moments. -/
abbrev ε (p : CellCase) : ℝ := 1/2^p.precision
variable {p : CellCase} {m : Mode}

/-- Uniform trials, including every empty observation class. -/
structure Law (p : CellCase) (m : Mode) (A : Obs p)
    (Z : p.Trial m → ℕ) (keep : p.Trial m → Prop) : Prop where
  bad : avg (fun z => if keep z then (0:ℝ) else 1) ≤ ε p
  discarded : avg (fun z => if keep z then 0 else
    pos (CellTable.target p m A z - Z z)) / load p ≤ ε p
  moment : ∀ j : ℕ, j ≤ p.H → ∀ w : p.Row m → ℝ, Weight w →
    |avg (fun z : p.Trial m => if keep z then
      w z.1 * (((Z z).descFactorial j : ℝ) - CellTable.target p m A z ^ j) else 0)| ≤ ε p

end PolylogExtractors.JointCells

namespace PolylogExtractors.JointCells
open Classical Finset

/-- One index from each flat source. -/
abbrev Point (p : CellCase) := Word p.k₁ × Word p.k₂

/-- An output at the prescribed length. -/
abbrev Answer (p : CellCase) (m : Mode) := Word (p.length m p.r)

/-- Embedded supports, seed, output and conditional fibers for the cell experiment. -/
structure Frame (p : CellCase) (m : Mode) where
  /-- Parameters of the seed map applied to sums of embedded support points. -/
  key : Seed
  /-- Embedding of the first support indices into the seed input space. -/
  X : Word p.k₁ ↪ Word key.n
  /-- Embedding of the second support indices into the seed input space. -/
  Y : Word p.k₂ ↪ Word key.n
  /-- Map producing the seed from the sum of the embedded inputs. -/
  G : Word key.n → Word key.d
  /-- Output at a prescribed seed and pair of support indices. -/
  out : Word key.d → Point p → Answer p m
  /-- Recovers the seed recorded in an output word. -/
  index : Answer p m → Word key.d
  index_out : ∀ s w, index (out s w) = s
  /-- Bits in each auxiliary label used to describe a rectangular fiber. -/
  g : ℕ
  /-- Label of the first index that selects the fiber's second factor. -/
  left : Word key.d → Word p.k₁ → Word g
  /-- Label of the second index that selects the fiber's first factor. -/
  right : Word key.d → Word p.k₂ → Word g
  /-- First indices in the fiber specified by the seed, right label and first index. -/
  fst : Word key.d → Word g → Word p.k₁ → Finset (Word p.k₁)
  /-- Second indices in the fiber specified by the seed, left label and second index. -/
  snd : Word key.d → Word g → Word p.k₂ → Finset (Word p.k₂)
  fibers : ∀ s x y x' y',
    (p.tag m y' = p.tag m y ∧ out s (x',y') = out s (x,y)) ↔
      x' ∈ fst s (right s y) x ∧ y' ∈ snd s (left s x) y
  separate : ∀ x y x' y', p.tag m y' = p.tag m y →
    X x' + Y y' = X x + Y y → (x',y') = (x,y)

namespace Frame
variable {p : CellCase} {m : Mode} (q : Frame p m)

/-- Seed computed from the sum of the embedded points. -/
@[expose] def β (w : Point p) := q.G (q.X w.1 + q.Y w.2)

/-- Points with the given disclosure and output at the prescribed seed. -/
@[expose] def base (z : p.Trial m) : Finset (Point p) :=
  univ.filter fun w => p.tag m w.2 = z.1.1 ∧ q.out (q.index z.2) w = z.2

/-- Restrict the candidate points to the specified observation. -/
@[expose] def deck (A : Obs p) (z : p.Trial m) : Finset (Point p) :=
  (q.base z).filter fun w => A w.1 w.2 = z.1.2

/-- Number of candidates whose computed seed agrees with the output index. -/
@[expose] def hits (A : Obs p) (z : p.Trial m) :=
  ((q.deck A z).filter fun w => q.β w = q.index z.2).card

/-- Size cutoff for a candidate set before observing its label. -/
abbrev U : ℕ := 2 ^ (q.key.d + (p.u+p.r) + 1)

/-- The candidate set meets the size cutoff. -/
@[expose] def keep (z : p.Trial m) := (q.base z).card ≤ q.U

/-- Seed quality, dimension and accuracy requirements for comparing moments. -/
structure Ready : Prop where
  good : q.key.joint q.G
  levels : p.u + 4 ≤ scale q.key.n + q.key.a + q.key.d
  rank : p.ρ = q.key.ρ
  order : p.H ≤ q.key.R
  room : q.g + q.key.k + q.key.a + 1 ≤ p.small
  small : p.u + p.r ≤ p.small
  kH : 4 ≤ p.H
  big : p.precision ≤ q.key.d
  strength : 10*p.H*q.key.d ≤ q.key.a

end Frame

end PolylogExtractors.JointCells

namespace PolylogExtractors.JointChanges.Plan
open Classical Finset

/-- Entropy remaining after the observation cost. -/
abbrev effective (p : Plan) := p.v.effective

/-- The numerical condition for trying an extra output bit. -/
abbrev second (p : Plan) := p.v.second

/-- Precision parameter for the auxiliary read. -/
@[expose] def u (p : Plan) := 100*p.B

/-- Error tolerance at this precision. -/
@[expose] def δ (p : Plan) : ℝ := 1 / 2^p.u

/-- Number of bits supplied to the seed parser. -/
@[expose] def e (p : Plan) := p.d+p.d

/-- Accuracy exponent required from the short seed. -/
@[expose] def a₀ (p : Plan) := 16*(p.t+1)*p.e

/-- Parameters of the short seed used in the comparison. -/
@[expose] def need (p : Plan) : Seed :=
  ⟨p.n,p.m/4,p.a₀,p.e,2*p.t+1,p.ρ⟩

/-- Equality in the length constraint before rounding. -/
@[expose] def exactLength (p : Plan) : Prop :=
  (p.t+1)*p.m+2*p.b = p.effective+2

/-- Set the least significant bit to zero. -/
@[expose] def reset {d : ℕ} (s : Word d) : Word d :=
  ListCase.unpack d (number s - number s % 2)

/-- Choose a reduced residue or apply the rare reset in the equality case. -/
@[expose] def parse (p : Plan) (extra : Bool) (z : Word p.e) : Word p.d :=
  if extra then ListCase.unpack p.d (number z % p.keep)
  else
    let s := ListCase.unpack p.d (number z)
    if p.exactLength ∧ number z / 2^p.d % 2^(10*p.B) = 0 then reset s else s

/-- Dimension and precision assumptions for the report experiment. -/
structure Setup (p : Plan) : Prop where
  dim : 1 ≤ p.v.n
  cap : p.k ≤ p.v.n
  changes : 1 ≤ p.t
  accuracy : 1 ≤ p.b
  many : p.t+1 ≤ p.n
  width : 12*p.u ≤ p.d
  room : 1000*p.a₀ ≤ p.m

end PolylogExtractors.JointChanges.Plan

namespace PolylogExtractors.JointCells
open Classical Finset

/-- Auxiliary error at twenty times the cell precision. -/
abbrev δ (p : CellCase) : ℝ := 1/2^(20*p.precision)

namespace Frame
variable {p : CellCase} {m : Mode} {q : Frame p m}

/-- The observation level sets here need no rank hypothesis. -/
@[expose] def Fresh (q : Frame p m) : Prop :=
  ∀ (A : Obs p) (T : p.Row m → Answer p m → ℝ),
    (∀ r z, 0 ≤ T r z ∧ T r z ≤ 1) →
    (avg fun s => avg fun x => avg fun y => T (p.tag m y,A x y) (q.out s (x,y))) ≤
      (avg fun x => avg fun y => avg (T (p.tag m y,A x y))) + 20 * δ p

end Frame

end PolylogExtractors.JointCells

namespace PolylogExtractors.JointChanges
open Classical Finset

/-- The word indexing the seed residue. -/
abbrev Plan.Code (p : Plan) := Word p.d

end PolylogExtractors.JointChanges

namespace PolylogExtractors.Expanded
open Classical Finset
open JointChanges (Plan)

/-- The data for the two signed moments. Under `Basic` the two lists enumerate
    their supports without repetition. Changes may take a word outside its support. -/
structure Experiment where
  /-- Numerical inputs. -/
  p : Plan
  /-- True for the construction omitting some answers. -/
  extra : Bool
  /-- First input, indexed by words of length `p.k`. -/
  X : Word p.k → Word p.n
  /-- The disclosed support can have a different entropy. -/
  ky : ℕ
  /-- The disclosed support points indexed by `ky`-bit words. -/
  Y : Word ky → Word p.n
  /-- Joint observation on the two original support indices. -/
  A : Word p.k → Word ky → Word p.obs
  /-- Substitutions on the first input. -/
  f : Changes p.n p.t
  /-- Substitutions on the second input. -/
  g : Changes p.n p.t
  /-- Data-dependent seed before parsing. -/
  G : Word p.n → Word p.e
  /-- One full-width hash family in both cases. -/
  H : Word p.d → Word p.n → Word (p.m + extra.toNat - p.d)

namespace Experiment

/-- Output bit length. -/
@[expose] def l (q : Experiment) := q.p.m + q.extra.toNat

/-- The set of possible seed words. -/
abbrev Ω (q : Experiment) := ↥(Set.range (q.p.parse q.extra))

/-- Output cells and all formal labels, including markers. -/
abbrev Cell (q : Experiment) := q.Ω × Word (q.l - q.p.d)

/-- An observation value and the list of translated reports. An unchanged
    argument has the marker none, regardless of its output value. -/
abbrev Label (q : Experiment) := Word q.p.obs × (Fin q.p.t → Option q.Cell)

/-- Number of labels after erasing only the changed hash values. -/
@[expose] def shapes (q : Experiment) : ℝ :=
  (2:ℝ)^q.p.obs * (1 + (Nat.card q.Ω:ℝ))^q.p.t

/-- Row in the uniform experiment. -/
abbrev Row (q : Experiment) := Word q.ky × q.Label

/-- A uniformly selected seed cell in a uniformly selected row. -/
abbrev Trial (q : Experiment) := q.Row × q.Cell

/-- The read applied to the first input. -/
abbrev hash (q : Experiment) := q.H

/-- Actual seed parsed from the designated map. -/
@[expose] def S (q : Experiment) (z : Word q.p.n) : q.p.Code :=
  q.p.parse q.extra (q.G z)

/-- Reference probability, with an independent uniform word before parsing. -/
@[expose] def prob (q : Experiment) (s : q.p.Code) : ℝ :=
  avg (fun z => if q.p.parse q.extra z = s then 1 else 0)

/-- Mean number per label. -/
@[expose] def base (q : Experiment) : ℝ := (2:ℝ)^q.p.k / Nat.card q.Label

/-- Constraints on the first index from the translated reported hashes. -/
@[expose] def inA (q : Experiment) (a : q.Label) (x : Word q.p.k) : Prop :=
  ∀ (i : Fin q.p.t) (z : q.Cell), a.2 i = some z → q.hash z.1.val (q.f i (q.X x)) = z.2

/-- The observation, marker decisions and reported seeds are tested jointly. -/
@[expose] def agrees (q : Experiment) (a : q.Label) (x : Word q.p.k) (y : Word q.ky) : Prop :=
  q.A x y = a.1 ∧ ∀ i,
    let z := q.f i (q.X x) + q.g i (q.Y y)
    match a.2 i with
    | none => z = q.X x + q.Y y
    | some u => z ≠ q.X x + q.Y y ∧ q.S z = u.1.val

/-- N in a row with its original label. -/
@[expose] def N (q : Experiment) (r : q.Row) : ℝ :=
  Nat.card {x // q.inA r.2 x ∧ q.agrees r.2 x r.1}

/-- N averaged over the second index. -/
@[expose] def bar (q : Experiment) (a : q.Label) := avg (fun y => q.N (y,a))

/-- Expected count at the target of the row. -/
@[expose] def mean (q : Experiment) (r : q.Row) := q.N r / Nat.card q.Cell

/-- Weight of the first point averaged over the second input. -/
@[expose] def wt (q : Experiment) (a : q.Label) (x : Word q.p.k) : ℝ :=
  avg (fun y => if q.inA a x ∧ q.agrees a x y then 1 else 0)

/-- Lower bound on point weight and upper bound on the conditional cell mass. -/
@[expose] def trim (q : Experiment) (a : q.Label) (z : q.Cell) (x : Word q.p.k) : Prop :=
  q.p.δ / q.shapes ≤ q.wt a x ∧
    (∑ u, if q.hash z.1.val (q.X u) = z.2 then q.wt a u / q.bar a else 0) ≤ 2 / 2^(q.l-q.p.d)

/-- Row and seed restrictions. -/
@[expose] def live (q : Experiment) (r : q.Row) (z : q.Cell) : Prop :=
  q.p.δ*q.base ≤ q.bar r.2 ∧ q.p.δ*q.bar r.2 ≤ q.N r ∧
  ∀ i w, r.2.2 i = some w → z.1 ≠ w.1

/-- Which first points are counted before the seed equation. -/
@[expose] def eligible (q : Experiment) (z : q.Trial) (x : Word q.p.k) : Prop :=
  q.inA z.1.2 x ∧ q.agrees z.1.2 x z.1.1 ∧ q.hash z.2.1.val (q.X x) = z.2.2 ∧
  q.trim z.1.2 z.2 x

/-- Count before imposing the seed equation. -/
@[expose] def W (q : Experiment) (z : q.Trial) : ℝ := Nat.card {x // q.eligible z x}

/-- Count after imposing the seed equation. -/
@[expose] def Z (q : Experiment) (z : q.Trial) : ℝ :=
  Nat.card {x // q.eligible z x ∧ q.S (q.X x + q.Y z.1.1) = z.2.1.val}

/-- Center at the reference probability, setting excluded cells to zero. -/
@[expose] def U (q : Experiment) (z : q.Trial) : ℝ :=
  if q.live z.1 z.2 then (q.Z z - q.prob z.2.1.val * q.W z) / Real.sqrt (q.mean z.1)
  else 0

/-- Initial hypotheses on dimensions, input embeddings and the seeded read. -/
structure Basic (q : Experiment) : Prop where
  scale : q.p.Setup
  more : q.extra = true → q.p.second
  injX : Function.Injective q.X
  injY : Function.Injective q.Y
  reader : Strong q.H (q.p.m-3*q.p.u) q.p.u

end Experiment

end PolylogExtractors.Expanded

namespace PolylogExtractors
open Classical

namespace Compression
open Finset
variable {m l j n k d r a p R t u v b : ℕ}

/-- Real-valued indicator of an event. -/
@[expose] def ind (P : Prop) : ℝ := if P then 1 else 0

end Compression

end PolylogExtractors

namespace PolylogExtractors.Expanded.Experiment
open Classical Finset
open JointChanges.Plan

/-- Original joint-seed assumptions with supports of arbitrary allowed sizes. -/
structure Full (q : Experiment) : Prop extends Basic q where
  observation : Observed q.A q.p.ρ
  generator : q.p.need.joint q.G
  enough : q.p.need.k ≤ q.ky

end PolylogExtractors.Expanded.Experiment

namespace PolylogExtractors.Expanded.Experiment
open Classical Finset
open JointChanges.Plan
variable {q : Experiment}

/-- Weighted first and second moments of the centered count. -/
@[expose] def SignedMoments : Prop :=
  ∀ q : Experiment, q.Full → ∀ Q : q.Row → q.Ω → ℝ, (∀ r s, 0 ≤ Q r s ∧ Q r s ≤ 2) →
    |avg (fun z : q.Trial => Q z.1 z.2.1 * Real.sqrt (q.mean z.1) * q.U z)| ≤ q.p.δ^10 ∧
    avg (fun z : q.Trial => Q z.1 z.2.1 * q.U z^2) ≤
      avg (fun z : q.Trial => Q z.1 z.2.1 * ((Nat.card q.Ω : ℝ)*q.prob z.2.1.val)) + 8*q.p.δ

end PolylogExtractors.Expanded.Experiment

namespace PolylogExtractors.Paper
open Classical Finset

/-- A bound for a single slope. -/
@[expose] def slope : Prop :=
  OneSlope

/-- A pointwise rank bound and its distributional consequence for products. -/
@[expose] def product : Prop :=
  ∀ {n ρ P T h : ℕ} {F : Word n → Word n → ℝ} (_ : ProductTest F ρ P T) (_ : 1 ≤ P) (_ : T*P ≤ h),
    EntryRank F (2^(196*(ρ+1)*h)) (1/(2:ℝ)^h) ∧ Lift.Profile F h (196*(ρ+1))

open Lift Compression in
/-- Profiling the event that no changed sum is the original sum. -/
@[expose] def distinct : Prop :=
  ∀ {n r h : ℕ} (_ : r+1 ≤ h) (f g : Changes n r),
    Profile (fun x y => ind (PolylogExtractors.distinct f g x y)) h 16

open JointCells in
/-- Moment comparison for a fixed observed family. -/
@[expose] def moments : Prop :=
  ∀ {p : CellCase} {m : Mode} {q : Frame p m} {A : Obs p}
    (_ : q.Ready) (_ : 2*p.precision ≤ q.key.d) (_ : q.Fresh)
    (_ : Observed A p.ρ),
    Law p m A (q.hits A) q.keep

/-- Weighted first and second moments of the centered count. -/
@[expose] def second : Prop :=
  Expanded.Experiment.SignedMoments

/-- Discrete slack at the last bit. -/
@[expose] def last : Prop :=
  JointChanges.LastBit

end PolylogExtractors.Paper

namespace PolylogExtractors.Verified

/-- Lemma 4.1 (`lem:slope`). One spread label suffices for Walsh cancellation under the stated rank
bounds. -/
theorem slope : Paper.slope := by sorry

/-- §4.2 (`sec:obsprod`). Products of signs obey both pointwise and distributional rank bounds. -/
theorem product : Paper.product := by sorry

/-- §8 (`sec:cover`). Excluding unchanged sums admits a low rank approximation for each product law.
-/
theorem distinct : Paper.distinct := by sorry

/-- Lemma 9.1 (`lem:compare`). The retained cell counts satisfy the weighted factorial moment
comparison. -/
theorem moments : Paper.moments := by sorry

/-- Lemma 13.1 (`second`). The centered counts obey weighted first and second moment bounds after
trimming. -/
theorem second : Paper.second := by sorry

/-- §14 (`sec:strict`). Integer counts and a signed tilt provide slack at the last bit. -/
theorem last : Paper.last := by sorry

end PolylogExtractors.Verified
