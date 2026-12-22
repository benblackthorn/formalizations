module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! # One dense input

The second input has the larger entropy bound. The length and profile comparisons disclose that
input. The hash result also treats ordered pairs and sums with the opposite input disclosed. The
rational changes use common field coordinates on each specified part.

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
scoped instance three : Nat.AtLeastTwo 3 := inferInstance
scoped instance four : Nat.AtLeastTwo 4 := inferInstance
scoped instance thirteen : Nat.AtLeastTwo 13 := inferInstance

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

/-- Data supplied to the evaluator. Only a canonical pair is used for a sum. -/
@[expose] def read {n : ℕ} (mode : Mode) (x y : Word n) : Word n × Word n :=
  bif mode then (x+y,0) else (x,y)

/-- Input bound polynomial in the common scale n, with absolute exponent. -/
@[expose] def Bounded {X : Type} (n r : X → ℕ) : Prop :=
  ∃ c : ℕ, ∀ x, r x ≤ (n x + 2)^c

/-- Values in a register have polynomially many bits. -/
@[expose] def Fits {X : Type} (n r : X → ℕ) : Prop :=
  ∃ c : ℕ, ∀ x, r x < 2^((n x + 2)^c)

/-- Cons a scalar onto the sequence of input registers. -/
@[expose] def push (a : ℕ) (v : ℕ → ℕ) (i : ℕ) : ℕ :=
  Nat.casesOn (motive := fun _ => ℕ) i a v

/-- Valid steps of a loop. At a step the program sees the loop counter,
    the previous state and the old input. It cannot query its future states. -/
abbrev Steps {X : Type} (r : X → ℕ) := (x : X) × Fin (r x)

/-- Deterministic uniform arithmetic programs with polynomial loop limits.
    X indexes the promised inputs. The only way to inspect x is to read
    its input registers. Each loop has one polynomial bit string as state.
    All bounds hold over the whole input family, including all iterations.
    The step is itself one program for the entire dependent index type. -/
inductive Program : {X : Type} → (X → ℕ) → (X → ℕ → ℕ) → (X → ℕ) → Prop where
  /-- A numerical constant. -/
  | const {X : Type} {n : X → ℕ} {v : X → ℕ → ℕ} (a : ℕ) :
      Program n v (fun _ => a)
  /-- Indexed read, including an explicit bound on the returned word. -/
  | load {X : Type} {n : X → ℕ} {v : X → ℕ → ℕ} {i : X → ℕ}
      (idx : Program n v i) (width : Fits n (fun x => v x (i x))) :
      Program n v (fun x => v x (i x))
  /-- Addition. -/
  | add {X : Type} {n : X → ℕ} {v : X → ℕ → ℕ} {f g : X → ℕ}
      (a : Program n v f) (b : Program n v g) : Program n v (fun x => f x + g x)
  /-- Truncated subtraction. -/
  | sub {X : Type} {n : X → ℕ} {v : X → ℕ → ℕ} {f g : X → ℕ}
      (a : Program n v f) (b : Program n v g) : Program n v (fun x => f x - g x)
  /-- Multiplication. -/
  | mul {X : Type} {n : X → ℕ} {v : X → ℕ → ℕ} {f g : X → ℕ}
      (a : Program n v f) (b : Program n v g) : Program n v (fun x => f x * g x)
  /-- Integer division, returning zero at divisor zero. -/
  | div {X : Type} {n : X → ℕ} {v : X → ℕ → ℕ} {f g : X → ℕ}
      (a : Program n v f) (b : Program n v g) : Program n v (fun x => f x / g x)
  /-- A bounded left shift of the constant one. -/
  | shift {X : Type} {n : X → ℕ} {v : X → ℕ → ℕ} {f : X → ℕ}
      (a : Program n v f) (len : Bounded n f) : Program n v (fun x => 2 ^ f x)
  /-- A test of zero with both branches defined. -/
  | branch {X : Type} {n : X → ℕ} {v : X → ℕ → ℕ} {f g h : X → ℕ}
      (a : Program n v f) (b : Program n v g) (c : Program n v h) :
      Program n v (fun x => if f x = 0 then g x else h x)
  /-- Iteration with a polynomial time and space bound. -/
  | loop {X : Type} {n : X → ℕ} {v : X → ℕ → ℕ} {r : X → ℕ}
      (state : X → ℕ → ℕ)
      (count : Program n v r) (time : Bounded n r)
      (start : Program n v (fun x => state x 0))
      (space : ∃ c : ℕ, ∀ x j, j ≤ r x → state x j < 2^((n x + 2)^c))
      (step : Program (fun z : Steps r => n z.1)
        (fun z => push z.2.val (push (state z.1 z.2.val) (v z.1)))
        (fun z => state z.1 (z.2.val+1))) :
      Program n v (fun x => state x (r x))

/-- Little-endian integer value of a word. -/
@[expose] def number {n : ℕ} (x : Word n) : ℕ := ∑ i, (x i).val * 2 ^ i.val

/-- Finite lists of natural numbers as zero-extended register files. -/
@[expose] def registers (l : List ℕ) (i : ℕ) : ℕ := l[i]?.getD 0

/-- A positive part over real numbers. -/
@[expose] def pos (x : ℝ) : ℝ := max x 0

/-- Allocation of a prescribed total mean over the observation values. -/
@[expose] def Feasible {J : ℕ} (lam : ℝ) (z : Fin J → ℝ) : Prop :=
  (∀ i, 0 ≤ z i) ∧ (∑ i, z i) = J * lam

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

/-- Parameter list for the program. -/
@[expose] def args (p : Context) : List ℕ := [p.n, p.k₁, p.k₂, p.u, p.ρ]

end Context

/-- Parameter tuples for a single evaluation of a two-argument program. -/
abbrev Calls {I : Type} (n : I → ℕ) := (i : I) × Word (n i) × Word (n i)

/-- A uniform construction on the indicated domain. Only two words and the
    listed numerical parameters are available, even if the type I is richer. -/
@[expose] def Construct {I : Type} (n m : I → ℕ) (args : I → List ℕ)
    (req : (i : I) → (Word (n i) × Word (n i) → Word (m i)) → Prop) : Prop :=
  ∃ F : (i : I) → Word (n i) × Word (n i) → Word (m i),
    (∀ i, req i (F i)) ∧
    Program (fun w : Calls n => n w.1)
      (fun w => registers (args w.1 ++ [number w.2.1, number w.2.2]))
      (fun w => number (F w.1 w.2))

end PolylogExtractors

namespace PolylogExtractors
open Classical

/-- Separate changes, with neither linearity nor injectivity required. -/
abbrev Changes (n t : ℕ) := Fin t → Word n → Word n

/-- A missing answer marks equality of the arguments before evaluation. -/
@[expose] def reports {n t l : ℕ} (mode : Mode) (f g : Changes n t)
    (F : Word n × Word n → Word l) (x y : Word n) : Fin t → Option (Word l) :=
  fun i => if read mode (f i x) (g i y) = read mode x y then none
    else some (F (read mode (f i x) (g i y)))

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

/-- Threshold for the number of other evaluations. -/
@[expose] def cutoff (v : ListCase) : ℕ := if v.b = 1 then 1 else 2^v.b

/-- Sufficient condition for sharpness of the base length. -/
@[expose] def first (v : ListCase) : Prop :=
  ((v.t:ℝ) - v.cutoff) * Real.logb 2 (1/(1 - v.eps)) ≤ v.slack

/-- The change in the allowed fraction above 1 minus the error. -/
@[expose] def increment (v : ListCase) : ℝ := (1-v.eps)/v.t

/-- The output fraction minimizing the cost of one additional bit. -/
@[expose] def preferred (v : ListCase) := 1-v.eps + v.increment

/-- The dimensionless quantity tested against the two constants. -/
@[expose] def ratio (v : ListCase) : ℝ :=
  v.eps * 2^v.slack * v.preferred^(v.t+1) / v.increment

/-- Second sufficient condition for the base length to be optimal. -/
@[expose] def blocked (v : ListCase) : Prop :=
  v.increment ≤ v.eps ∧ 7/4 ≤ v.ratio

/-- Sufficient condition for an extra output bit. -/
@[expose] def second (v : ListCase) : Prop :=
  v.increment ≤ v.eps ∧ v.ratio ≤ 4/9

/-- The base map can use all outputs on a fixed row or column,
    or all sums in the sum problem. -/
@[expose] def onto (v : ListCase) (mode : Mode) {l : ℕ}
    (F : Word v.n × Word v.n → Word l) : Prop :=
  bif mode then Function.Surjective (fun z => F (z,0))
  else
    (∃ x, Function.Surjective (fun y => F (x,y))) ∨
    (∃ y, Function.Surjective (fun x => F (x,y)))

/-- Readable input parameters for either program. -/
@[expose] def args (v : ListCase) : List ℕ := [v.n,v.k,v.b,v.t,v.obs,v.ρ]

end ListCase

namespace Disclosure

/-- Dimension passed to the sum construction. -/
@[expose] def ambient (b : Mode) (n : ℕ) := bif b then n else n+n

end Disclosure

/-- Bounded real weights on one input. -/
@[expose] def Weight {X : Type} (u : X → ℝ) : Prop := ∀ x, |u x| ≤ 1

end PolylogExtractors

namespace PolylogExtractors
open Classical

/-- For positive V this is 1 plus the ceiling of log₂ max(1,j/V).
    Rounding the ratio up before taking the ceiling logarithm is exact. -/
@[expose] def readRatio (V j : ℕ) : ℕ :=
  1 + Nat.clog 2 (max 1 ((j + V - 1) / V))

end PolylogExtractors

namespace PolylogExtractors.Dense.Weil
open Polynomial Finset
variable {F : Type*} [Field F] {Q H ν j : ℕ}

/-- The absolute trace, regarded as taking values in the extension field. -/
@[expose] def tr (ν : ℕ) (x : F) := ∑ i ∈ range ν, x^(2^i)

end PolylogExtractors.Dense.Weil

namespace PolylogExtractors
open Classical

/-- Parameters for Theorem 1.2 and the experiment of Section 9. -/
structure CellCase extends Context where
  /-- Output loss in addition to the observation. -/
  r : ℕ
  /-- Number of factorial moments. -/
  H : ℕ

end PolylogExtractors

namespace PolylogExtractors
open Classical
open Finset
variable {X : Type} [Fintype X] {k : ℕ} {s : Finset X} {n : ℕ}

/-- Flat law on a specified set. -/
@[expose] def flat (s : Finset X) (x : X) : ℝ :=
  if x ∈ s then 1 / (s.card:ℝ) else 0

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

/-- Negative binary logarithm of the permitted error. -/
abbrev b (p : Plan) := p.v.b

/-- Number of changed evaluations. -/
abbrev t (p : Plan) := p.v.t

/-- Number of bits in the observation. -/
abbrev obs (p : Plan) := p.v.obs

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

/-- Number of available residues in the full or reduced alphabet. -/
@[expose] def slots (p : Plan) (extra : Bool) := if extra then p.keep else 2^p.d

/-- The low seed bits encode an available residue. -/
@[expose] def legal (p : Plan) (extra : Bool) (z : ℕ) :=
  z % 2^p.d < p.slots extra

/-- Every row and column uses exactly the prescribed output letters. -/
@[expose] def alphabet (p : Plan) (extra : Bool) {l : ℕ}
    (F : Word p.v.n × Word p.v.n → Word l) : Prop :=
  ∀ (z : Word p.v.n) (w : Word l),
    ((∃ x, F (read p.mode x z) = w) ↔ p.legal extra (number w)) ∧
    ((∃ y, F (read p.mode z y) = w) ↔ p.legal extra (number w))

end Plan

end PolylogExtractors.JointChanges

namespace PolylogExtractors.JointCells
open Classical

/-- An evaluator at the length for this problem and loss. -/
abbrev Output (p : CellCase) (m : Mode) := Word p.n × Word p.n → Word (p.length m p.r)

/-- Average cell size before conditioning on the observation. -/
abbrev load (p : CellCase) : ℝ := 2^p.r

end PolylogExtractors.JointCells

namespace PolylogExtractors
open Classical

namespace Sampling
open Real Finset
variable {N R s i j : ℕ}
variable {n l : ℕ} {f : ℝ}

/-- Binomial mass. The coefficient vanishes outside the support. -/
@[expose] def bin (n : ℕ) (f : ℝ) (i : ℕ) : ℝ := n.choose i * f^i * (1-f)^(n-i)

end Sampling

end PolylogExtractors

namespace PolylogExtractors.Dense.Weil
open Polynomial Finset
variable {F : Type*} [Field F] [Fintype F] [CharP F 2] {ν j : ℕ} {P W : F[X]}

/-- Two to the integer part of half the field extension degree. -/
@[expose] def root (ν : ℕ) : ℕ := 2^(ν/2)

end PolylogExtractors.Dense.Weil

namespace PolylogExtractors
open Classical Finset

/-- Averaged deficit of a binomial random variable below its own mean. -/
@[expose] def binLoss (R : ℕ) (z : ℝ) : ℝ :=
  ∑ i ∈ range (R+1), pos (z-i) * Sampling.bin R (z/R) i

/-- Average binomial shortfall per unit of load. -/
@[expose] def binObjective {J : ℕ} (R : ℕ) (lam : ℝ) (z : Fin J → ℝ) : ℝ :=
  (∑ i, binLoss R (z i)) / (J*lam)

/-- The finite preimage profile. At a feasible allocation each mean is
at most J times the common average. We use this when J times that
average is at most R. -/
@[expose] def phi (R J : ℕ) (lam : ℝ) : ℝ :=
  sSup {v | ∃ z : Fin J → ℝ, Feasible lam z ∧ v = binObjective R lam z}

end PolylogExtractors

namespace PolylogExtractors
open Classical
variable {X Y Z : Type} {n f g h r : X → ℕ} {m : Y → ℕ}
  {v : X → ℕ → ℕ} {w : Y → ℕ → ℕ} {π : Y → X}

namespace Place
open Finset

/-- An indexed digit. -/
@[expose] def get (b A i : ℕ) := A / b^i % b
variable {b A i j t : ℕ} {p : ℕ → ℕ}

/-- The first m bits of an integer. -/
@[expose] def word (m a : ℕ) : Word m := fun i => (get 2 a i.val : ZMod 2)

end Place

end PolylogExtractors

namespace PolylogExtractors
open Classical Finset

namespace Context

/-- The deficit after disclosing the observation, in bits. -/
@[expose] def lack (p : Context) (mode : Mode) :=
  Disclosure.ambient mode p.n - p.available mode + p.u

end Context

end PolylogExtractors

namespace PolylogExtractors.Dense.RatTest
open Polynomial Finset Classical

/-- Keep all candidate poles, including removable singularities. -/
structure Term (F : Type) [Field F] where
  /-- Numerator polynomial before cancellation of common factors. -/
  num : F[X]
  /-- Denominator retaining every candidate pole, including removable ones. -/
  den : F[X]
  nz : den ≠ 0

namespace Term
variable {F I : Type} [Field F] {x : F} {a : Term F} {d : ℕ}

/-- The denominator is nonzero at the evaluation point. -/
@[expose] def Regular (a : Term F) (x : F) := eval x a.den ≠ 0

/-- Value of the rational expression, with division by zero returning zero. -/
@[expose] def val (a : Term F) (x : F) := eval x a.num / eval x a.den

/-- Common degree bound on the numerator and denominator. -/
@[expose] def Deg (a : Term F) (d : ℕ) := a.num.natDegree ≤ d ∧ a.den.natDegree ≤ d

end Term

end PolylogExtractors.Dense.RatTest

namespace PolylogExtractors.Maximum
open Classical Finset

/-- r=2b−2. -/
structure Goal extends Context where
  /-- Output loss parameter equal to twice the error exponent minus two. -/
  r : ℕ

/-- The evaluator receives the context followed by the loss parameter. -/
@[expose] def Goal.data (p : Goal) := p.args ++ [p.r]

end PolylogExtractors.Maximum

namespace PolylogExtractors.Dense.Binary
open Polynomial Finset Classical

/-- The tower retains one bounded-degree test point and one nontrivial additive class. -/
structure View where
  /-- Field at the current stage of the binary extension tower. -/
  F : Type
  [field : Field F]
  [alg : Algebra (ZMod 2) F]
  /-- Number of binary coordinates representing each field element. -/
  len : ℕ
  /-- Strict degree cutoff for the nonvanishing test at θ. -/
  width : ℕ
  /-- Binary linear equivalence between field elements and their coordinate words. -/
  coord : F ≃ₗ[ZMod 2] Word len
  /-- Element outside the image of the map sending r to r²+r. -/
  c : F
  /-- Evaluation point avoiding roots of all nonzero binary polynomials of degree below `width`. -/
  θ : F
  nonsplit : ∀ r : F, r^2 ≠ c + r
  free : ∀ P : (ZMod 2)[X], P ≠ 0 → P.natDegree < width → aeval θ P ≠ 0

attribute [instance] View.field View.alg

end PolylogExtractors.Dense.Binary

namespace PolylogExtractors.Dense.Binary

namespace View

/-- Interpret the low bits of a number as a field element. -/
@[expose] def read (T : View) (x : ℕ) := T.coord.symm (Place.word T.len x)

end View

end PolylogExtractors.Dense.Binary

namespace PolylogExtractors.Dense.Seed
open Binary Finset Classical
variable {v : View} {n d m : ℕ}

/-- Pass from a binary word to the selected field coordinates. -/
@[expose] def embed (v : View) (x : Word n) : v.F := v.read (number x)

end PolylogExtractors.Dense.Seed

namespace PolylogExtractors.Dense
open Finset Classical
variable {X Y X' Y' : Type} {w : ℕ} {P : X → Y → Prop} {S : Set Y}

/-- On S, the indicator is a finite sum of separate products with bounded coefficient mass. -/
@[expose] def Level (P : X → Y → Prop) (S : Set Y) (w : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (c : I → ℝ) (A : I → X → ℝ) (B : I → Y → ℝ),
    (∑ i, |c i|) ≤ 2^w ∧ (∀ i, Weight (A i)) ∧ (∀ i, Weight (B i)) ∧
    ∀ x y, y ∈ S → (if P x y then (1:ℝ) else 0) = ∑ i, c i * (A i x*B i y)

end PolylogExtractors.Dense

namespace PolylogExtractors.Dense
open Finset Classical

/-- One extra label bit is harmless. This convention handles a nonintegral rate. -/
@[expose] def width (γ : ℝ) (n : ℕ) := ⌈γ*n/4⌉₊

/-- Impose the coefficient mass bound separately on every part of the second input. -/
@[expose] def OnParts {X Y U : Type} {t : ℕ} (c : Y → Word t) (A : X → Y → U)
    (w : ℕ) : Prop :=
  ∀ i u, Level (fun x y => A x y = u) {y | c y = i} w

end PolylogExtractors.Dense

namespace PolylogExtractors.Dense
open Classical

/-- Entropy cost of comparing moments when the second input is dense. -/
abbrev cellCharge (p : CellCase) := p.H^2 * (scale p.n+p.u+p.r) + p.H*p.ρ

end PolylogExtractors.Dense

namespace PolylogExtractors.Dense.Seed
open Binary RatTest Polynomial Finset Classical
variable {U Y I : Type} [Fintype U] [Fintype Y] [Fintype I] [DecidableEq I]
  {n h k d R G A m D : ℕ} {μ : U → ℝ} {η : Y → ℝ} {S : Set (Word n)}

/-- Field coordinates and no pole are only required on the indicated part. -/
@[expose] def RationalOn (v : View) (D : ℕ) (S : Set (Word n)) (g : Word n → Word n) : Prop :=
  ∃ K : Term v.F, K.Deg D ∧ ∀ y ∈ S,
    K.Regular (embed v y) ∧ K.val (embed v y) = embed v (g y)

end PolylogExtractors.Dense.Seed

namespace PolylogExtractors.Expanded
open Classical Finset PolylogExtractors.Dense Dense.Binary
open JointChanges (Plan)

/-- The observation width is v.obs and the logarithmic coefficient budget is v.ρ. -/
abbrev charge (v : ListCase) :=
  (v.t+1)^2 * Nat.clog 2 (2*(v.t+1)) * (scale v.n+v.b+v.obs) + (v.t+1)*v.ρ

/-- Sizes and entropy threshold for the single-column test. -/
@[expose] def valid (B : ℕ) (v : ListCase) :=
  1 ≤ v.n ∧ 2*v.k ≤ v.n ∧ 1 ≤ v.b ∧ 1 ≤ v.t ∧ B*charge v ≤ v.k

end PolylogExtractors.Expanded

namespace PolylogExtractors.Shortfall
open Classical Finset
variable {n m u R : ℕ}

/-- Distance from uniform given the observation and, for a sum, the second input. -/
@[expose] def adv (mode : Mode) (μ ν : Word n → ℝ) (A : Word n → Word n → Word u)
    (F : Word n → Word n → Word m) :=
  bif mode then distance μ ν (fun _ _ => 1) (fun x y => (y,A x y)) F
  else distance μ ν (fun _ _ => 1) A F

end PolylogExtractors.Shortfall

namespace PolylogExtractors.Coordinates
open Classical Finset
open PolylogExtractors.Dense Dense.Binary
open JointChanges (Plan)

/-- Changes on the dense summand are rational on each part in the given coordinates. -/
@[expose] def robust (γ : ℝ) (V : ℕ → View) (D : ℕ) (v : ListCase) {l : ℕ}
    (F : Word v.n × Word v.n → Word l) : Prop :=
  ∀ k : ℕ, (1/2+γ)*v.n ≤ k → ∀ μ ν, Source μ v.k → Source ν k →
  ∀ (c : Word v.n → Word (width γ v.n)) (A : Word v.n → Word v.n → Word v.obs),
    OnParts c A v.ρ → ∀ f g : Changes v.n v.t,
    (∀ i j, Dense.Seed.RationalOn (V v.n) D {y | c y = i} (g j)) →
    distance μ ν (fun _ _ => 1) (fun x y => (y,A x y,reports .sum f g F x y))
      (fun x y => F (read .sum x y)) ≤ v.eps

/-- The trinomial power basis followed by r ordered quadratic extensions.
The low half encodes the constant coefficient and the high half the coefficient of T. -/
@[expose] def towerBasis (j : ℕ) : ℕ → View → Prop
  | 0, v =>
      v.len = 2*3^j ∧ v.width = v.len ∧ v.c = v.θ^(3^j) ∧ v.θ^v.len = 1+v.c ∧
        ∀ x : v.F, x = ∑ i : Fin v.len, v.coord x i • (v.θ^i.val)
  | r+1, v =>
      ∃ u : View, towerBasis j r u ∧ v.len = u.len+u.len ∧ v.width = u.width ∧
        ∃ pair : u.F → u.F → v.F, v.c = pair 0 u.c ∧ v.θ = pair u.θ 0 ∧
          (∀ x y, number (v.coord (pair x y)) = number (Fin.append (u.coord x) (u.coord y))) ∧
          ∀ x y a b, pair x y * pair a b = pair (x*a + u.c*y*b) (x*b + y*a + y*b)

/-- A common height bound and the least admissible degree at each input length. -/
@[expose] def leastTower (V : ℕ → View) : Prop :=
  (∀ n, n ≤ (V n).len) ∧
    ∃ R : ℕ, ∀ n,
      (∃ r j : ℕ, r ≤ R ∧ towerBasis j r (V n)) ∧
      ∀ r j : ℕ, r ≤ R → n ≤ 2^(r+1)*3^j → (V n).len ≤ 2^(r+1)*3^j

/-- One coordinate system for each input width, common to both programs and all partitions. -/
@[expose] def construction (γ : ℝ) (D : ℕ) : Prop :=
  ∃ B C : ℕ, ∃ V : ℕ → View, 1 ≤ B ∧ 1 ≤ C ∧
    leastTower V ∧ (∀ v, Expanded.valid B v → (V v.n).len ≤ 2*v.n) ∧
    Construct (fun i : {v : ListCase // Expanded.valid B v} => i.val.n)
      (fun i => i.val.m) (fun i => i.val.args)
      (fun i F => robust γ V D i.val F ∧ i.val.onto .sum F ∧
        (Plan.mk i.val .sum C).alphabet false F) ∧
    Construct (fun i : {v : ListCase // Expanded.valid B v ∧ v.second} => i.val.n)
      (fun i => i.val.m+1) (fun i => i.val.args)
      (fun i F => robust γ V D i.val F ∧ (Plan.mk i.val .sum C).alphabet true F)

/-- No assumption about the competitors' coordinate systems is needed. -/
@[expose] def bounds (γ : ℝ) (D : ℕ) : Prop :=
  ∃ B : ℕ, 1 ≤ B ∧ ∀ v, Expanded.valid B v → ∀ (V : ℕ → View) l, ∀ F : Word v.n × Word v.n → Word l,
    robust γ V D v F →
      l ≤ v.m+1 ∧ (v.first ∨ v.blocked ∨ v.onto .sum F → l ≤ v.m) ∧
        (v.t = 1 ∨ 2 ≤ v.b ∧ v.t ≤ 2^v.b → l ≤ v.m)

end PolylogExtractors.Coordinates

namespace PolylogExtractors.JointCells

/-- Support volume in the cell model. -/
@[expose] def volume (p : CellCase) (m : Mode) :=
  2^(p.toContext.lack m + p.r)

/-- Worst expected shortfall over observation laws. -/
@[expose] def Profile (p : CellCase) (m : Mode) :=
  phi (volume p m) (2^p.u) (load p)

/-- Accuracy allowance for the two cell estimates. -/
@[expose] def fee (sharp : Bool) (H : ℕ) (x : ℝ) :=
  if sharp then 5/2^H else 2400003/((H:ℝ)*Real.sqrt x)

end PolylogExtractors.JointCells

namespace PolylogExtractors.Density
open Classical Finset PolylogExtractors.Dense JointCells Maximum

/-- The comparison always keeps Y together with the observation. -/
@[expose] def Strong (γ : ℝ) (p : Context) {l : ℕ} (ε : ℝ)
    (F : Word p.n × Word p.n → Word l) :=
  ∀ μ ν : Word p.n → ℝ, Source μ p.k₁ → Source ν p.k₂ →
    ∀ (c : Word p.n → Word (Dense.width γ p.n)) (A : Word p.n → Word p.n → Word p.u),
      OnParts c A p.ρ →
      Shortfall.adv .sum μ ν A (fun x y => F (read .sum x y)) ≤ ε

/-- Admissible thresholds when the dense input is disclosed. -/
abbrev valid (γ : ℝ) (C : ℕ) (p : Goal) :=
  1 ≤ p.n ∧ 2*p.k₁ ≤ p.n ∧ p.k₂ ≤ p.n ∧ (1/2+γ)*p.n ≤ p.k₂ ∧
    C*(scale p.n+p.u+p.r+p.ρ) ≤ p.k₁

/-- Parameters for the exact length construction. -/
abbrev LengthCases (γ : ℝ) (C : ℕ) := {p : Goal // valid γ C p}

/-- Every longer output fails for an observation of the first input alone. -/
@[expose] def Limit (p : Goal) : Prop :=
  ∀ (l : ℕ) (ε : ℝ), 0 ≤ ε → (2:ℝ)^(p.r+2)*ε^2 = 1 → p.length .sum p.r < l →
    ∀ F : Word p.n → Word p.n → Word l, ∃ μ ν, ∃ f : Word p.n → Word p.u,
      Source μ p.k₁ ∧ Source ν p.k₂ ∧ ε < Shortfall.adv .sum μ ν (fun x _ => f x) F

/-- Half-bit lengths, including the one-sided optimality statement for maps on pairs. -/
@[expose] def Length (γ : ℝ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧
    Construct (fun i : LengthCases γ C => i.val.n)
      (fun i => i.val.length .sum i.val.r) (fun i => i.val.data)
      (fun i F => i.val.u+i.val.r+24 ≤ i.val.small ∧
        (∀ ε : ℝ, 0 ≤ ε → (2:ℝ)^(i.val.r+2)*ε^2 = 1 →
          Strong γ i.val.toContext ε F) ∧ Limit i.val)

/-- Admissible orders and entropy bounds for comparison of the deficit. -/
abbrev CurveCases (γ : ℝ) (C : ℕ) :=
  {p : CellCase // 1 ≤ p.n ∧ 2*p.k₁ ≤ p.n ∧ p.k₂ ≤ p.n ∧ (1/2+γ)*p.n ≤ p.k₂ ∧
    4 ≤ p.H ∧ 4 ∣ p.H ∧ C*cellCharge p ≤ p.k₁}

/-- Optimized binomial shortfall at the given capacity and load. -/
abbrev profile (p : CellCase) :=
  JointCells.Profile p .sum

/-- The sharper exponential or the general moment allowance. -/
abbrev slack (p : CellCase) (b : Bool) :=
  JointCells.fee b p.H (JointCells.load p)

/-- Lower bound on the error for every proposed sum extractor. -/
@[expose] def ProfileBound (p : CellCase) : Prop :=
  ∀ F : Word p.n → Word p.n → Word (p.length .sum p.r),
    ∃ μ ν, ∃ f : Word p.n → Word p.u, Source μ p.k₁ ∧ Source ν p.k₂ ∧
      profile p - 13*Real.sqrt (load p) * (2^p.u/(2:ℝ)^p.k₁) ≤
        Shortfall.adv .sum μ ν (fun x _ => f x) F

/-- A uniform upper bound and the matching lower comparison. -/
@[expose] def Curve (γ : ℝ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧
    Construct (fun i : CurveCases γ C => i.val.n)
      (fun i => i.val.length .sum i.val.r) (fun i => i.val.args ++ [i.val.r,i.val.H])
      (fun i F => i.val.u+i.val.r ≤ i.val.small ∧
        (∀ b : Bool, (b = true → min (2^(i.val.lack .sum+i.val.r)) (128*2^i.val.r) ≤ i.val.H) →
          Strong γ i.val.toContext (profile i.val + slack i.val b) F) ∧
          ProfileBound i.val)

end PolylogExtractors.Density

namespace PolylogExtractors.Expanded
open Classical Finset

/-- The disclosed input is uniform. All changes on that input are constant. -/
@[expose] def rowError {n l t u : ℕ} (mode : Mode) (F : Word n × Word n → Word l)
    (p : Word n → ℝ) (a : Word n → Word u) (f : Changes n t) (y₀ : Word n) : ℝ :=
  distance p (flat univ) (fun _ _ => 1)
    (fun x y => (y,a x,reports mode f (fun _ _ => y₀) F x y))
    (fun x y => F (read mode x y))

/-- Disclose uniform Y and change it to a common constant for all reports. -/
@[expose] def Protected (v : ListCase) (mode : Mode) {l : ℕ}
    (F : Word v.n × Word v.n → Word l) : Prop :=
  ∀ p, Source p v.k → ∀ (a : Word v.n → Word v.obs) (f : Changes v.n v.t) (y₀ : Word v.n),
    rowError mode F p a f y₀ ≤ v.eps

end PolylogExtractors.Expanded

namespace PolylogExtractors.Dense
open Classical Finset JointCells

/-- Entropies are in input order. The short support is first. -/
structure HashJob extends Context where
  /-- Extra output loss beyond observation width, twice the error exponent minus two. -/
  r : ℕ

namespace HashJob

/-- Reverse the entropy bounds to disclose the first input in the sum problem. -/
@[expose] def rev (p : HashJob) : CellCase :=
  ⟨⟨p.n,p.k₂,p.k₁,p.u,p.ρ⟩,p.r,4⟩

/-- Basic precision cost of the hash construction. -/
abbrev B (p : HashJob) := scale p.n+p.u+p.r

/-- Read cost with the coefficient mass allowance added. -/
abbrev charge (p : HashJob) := p.B * readRatio p.B p.n + p.ρ

end HashJob

end PolylogExtractors.Dense

namespace PolylogExtractors.Density
open Classical Finset PolylogExtractors.Dense JointCells Maximum
open scoped Pointwise

/-- Points of nonzero mass. -/
abbrev support {n : ℕ} (ν : Word n → ℝ) := univ.filter fun y => ν y ≠ 0

/-- Cardinality bound for the threefold sum of the support. -/
@[expose] def Triple {n : ℕ} (ν : Word n → ℝ) (k Δ : ℕ) :=
  let S := support ν
  (S + S + S).card ≤ 2^(k+Δ)

/-- High entropy or the lower entropy bound with a restricted triple sum. -/
@[expose] def Large (γ : ℝ) (p : HashJob) (ν : Word p.n → ℝ) :=
  (3/4+γ)*p.n ≤ p.k₂ ∨
    ∃ Δ : ℕ, 4 ≤ Δ ∧ (1/2+γ)*p.n + Δ ≤ p.k₂ ∧ Triple ν p.k₂ Δ

/-- Separate inputs may use X as the first argument. In sum mode disclose X. -/
@[expose] def excess {n u l : ℕ} (m : Mode) (μ ν : Word n → ℝ)
    (A : Word n → Word n → Word u) (F : Word n → Word n → Word l) :=
  bif m then distance μ ν (fun _ _ => 1) (fun x y => (x,A x y)) F
  else distance μ ν (fun _ _ => 1) A F

/-- Security against the admitted observations in either density regime. -/
@[expose] def Retains (γ : ℝ) (p : HashJob) (m : Mode) (F : Output p.rev m) :=
  ∀ μ ν : Word p.n → ℝ, Source μ p.k₁ → Source ν p.k₂ → Large γ p ν →
    ∀ (c : Word p.n → Word (Dense.width γ p.n)) (A : Word p.n → Word p.n → Word p.u),
      OnParts c A p.ρ → ∀ ε : ℝ, 0 ≤ ε → (2:ℝ)^(p.r+2)*ε^2 = 1 →
        excess m μ ν A (fun x y => F (read m x y)) ≤ ε

/-- A competing map is given both inputs. For either rate alternative the
triple sum of the second support has size at most 2^(k₂+4). -/
@[expose] def Tight (γ : ℝ) (p : HashJob) (m : Mode) :=
  (m = .sum → 4 ≤ p.n-p.k₂+p.u) →
  ∀ (l : ℕ) (ε : ℝ), 0 ≤ ε → (2:ℝ)^(p.r+2)*ε^2 = 1 → p.rev.length m p.r < l →
    ∀ F : Word p.n → Word p.n → Word l, ∃ μ ν, ∃ f : Word p.n → Word p.u,
      Source μ p.k₁ ∧ Source ν p.k₂ ∧ Triple ν p.k₂ 4 ∧ Large γ p ν ∧
      ε < excess m μ ν (fun x y => if m = .pair then f x else f y) F

/-- Numerical inputs to the uniform hash construction. -/
abbrev HashCases (γ : ℝ) (C : ℕ) :=
  {p : HashJob // 1 ≤ p.n ∧ 2*p.k₁ ≤ p.n ∧ p.k₂ ≤ p.n ∧
    ((3/4+γ)*p.n ≤ p.k₂ ∨ (1/2+γ)*p.n + 4 ≤ p.k₂) ∧ C*p.charge ≤ p.k₁}

/-- One evaluation algorithm per mode for both alternatives and all observations. -/
@[expose] def Hash (γ : ℝ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ m : Mode,
    Construct (fun i : HashCases γ C => i.val.n)
      (fun i => i.val.rev.length m i.val.r) (fun i => i.val.args ++ [i.val.r])
      (fun i F => i.val.u+i.val.r+24 ≤ i.val.small ∧
        Retains γ i.val m F ∧ Tight γ i.val m)

end PolylogExtractors.Density

namespace PolylogExtractors.Paper
open Classical Finset

/-- Extraction when disclosing the dense summand. -/
@[expose] def density : Prop :=
  ∀ γ : ℝ, 0 < γ → γ < 1/2 → Density.Length γ ∧ Density.Curve γ

/-- Rational changes on the dense summand, in common field coordinates. -/
@[expose] def rational : Prop :=
  ∀ {γ : ℝ} {D : ℕ}, 0 < γ → γ < 1/2 → 1 ≤ D →
    Coordinates.construction γ D ∧ Coordinates.bounds γ D

/-- Test uniform Y, observations of X alone and changes sending Y to one common word. -/
@[expose] def column : Prop :=
  ∃ B : ℕ, 1 ≤ B ∧ ∀ v, Expanded.valid B v → ∀ l, ∀ F : Word v.n × Word v.n → Word l,
    Expanded.Protected v .sum F →
      l ≤ v.m+1 ∧ (v.first ∨ v.blocked ∨ v.onto .sum F → l ≤ v.m) ∧
        (v.t = 1 ∨ 2 ≤ v.b ∧ v.t ≤ 2^v.b → l ≤ v.m)

open Polynomial Dense.Weil in
/-- Cancellation for a rational function with a simple pole. -/
@[expose] def characterSum : Prop :=
  ∀ {F : Type} [Field F] [Fintype F] [CharP F 2] {ν j : ℕ}
    {P W : F[X]} {x : F} (_ : Fintype.card F = 2^ν) (_ : 1 ≤ j)
    (_ : P.natDegree ≤ j) (_ : W.natDegree ≤ j)
    (_ : rootMultiplicity x W = 1) (_ : eval x P ≠ 0)
    (u : F → ℝ) (_ : Weight u)
    (_ : ∀ z, eval z W ≠ 0 → u z = sign (tr ν (eval z P / eval z W) = 0)),
    |∑ z, u z| ≤ 86*(root ν:ℝ)*j

/-- Reversed disclosure and pairs, including the triple sum condition. -/
@[expose] def shifts : Prop :=
  ∀ γ : ℝ, 0 < γ → γ < 1/4 → Density.Hash γ

/-- Widths are computable on the public registers even when data follow. -/
@[expose] def evaluable {I : Type} (n m : I → ℕ) (args : I → List ℕ) : Prop :=
  ∀ {X : Type} (i : X → I) (tail : X → List ℕ),
    Program (fun x => n (i x)) (fun x => registers (args (i x) ++ tail x)) (fun x => m (i x)) ∧
    Bounded (fun x => n (i x)) (fun x => m (i x))

/-- Computing output lengths for the dense and rational cases, including reversed disclosure. -/
@[expose] def denseWidths : Prop :=
  (∀ (γ : ℝ) {C : ℕ}, 1 ≤ C → ∀ b : Mode,
    evaluable (fun i : Density.LengthCases γ C => i.val.n)
      (fun i => i.val.length .sum i.val.r) (fun i => i.val.data) ∧
    evaluable (fun i : Density.CurveCases γ C => i.val.n)
      (fun i => i.val.length .sum i.val.r) (fun i => i.val.args ++ [i.val.r,i.val.H]) ∧
    evaluable (fun i : Density.HashCases γ C => i.val.n)
      (fun i => i.val.rev.length b i.val.r) (fun i => i.val.args ++ [i.val.r])) ∧
  ∀ {I : Type} {C : ℕ}, 1 ≤ C → ∀ (p : I → ListCase),
    (∀ i, Expanded.valid C (p i)) → ∀ extra : Bool,
    evaluable (fun i => (p i).n) (fun i => (p i).m + extra.toNat) (fun i => (p i).args)

end PolylogExtractors.Paper

namespace PolylogExtractors.Paper

open Polynomial Dense.Weil in
/-- Cancellation with arbitrary complex values of modulus at most one at zeros of `W`. -/
@[expose] def characterSumComplex : Prop :=
  ∀ {F : Type} [Field F] [Fintype F] [CharP F 2] {ν j : ℕ}
    {P W : F[X]} {x : F} (_ : Fintype.card F = 2^ν) (_ : 1 ≤ j)
    (_ : P.natDegree ≤ j) (_ : W.natDegree ≤ j)
    (_ : rootMultiplicity x W = 1) (_ : eval x P ≠ 0)
    (u : F → ℂ) (_ : ∀ z, ‖u z‖ ≤ 1)
    (_ : ∀ z, eval z W ≠ 0 → u z = (sign (tr ν (eval z P / eval z W) = 0) : ℂ)),
    ‖∑ z, u z‖ ≤ 86*(root ν:ℝ)*j

end PolylogExtractors.Paper

namespace PolylogExtractors.Verified

/-- Theorem 15.1 (`thm:dense`). With the dense summand disclosed, the length and finite error
estimates both hold. -/
theorem density : Paper.density := by sorry

/-- Theorem 15.1 (`thm:dense`). The report comparison extends to rational changes of the dense input
on each part. -/
theorem rational : Paper.rational := by sorry

/-- Theorem 15.1 (`thm:dense`). For the converse take Y uniform and change Y to one
common word in all reports. -/
theorem column : Paper.column := by sorry

/-- §15 (`sec:dense`). A simple pole suffices for cancellation of the trace sign away from the
poles. -/
theorem characterSum : Paper.characterSum := by sorry

/-- Theorem 15.2 (`thm:shifts`). Pairs and reversed disclosure attain the indicated lengths under
either density condition. -/
theorem shifts : Paper.shifts := by sorry

/-- §15. The output widths are computable before either input is supplied. -/
theorem denseWidths : Paper.denseWidths := by sorry

/-- Section 15. Allow complex values of modulus at most one at zeros of `W`. -/
theorem characterSumComplex : Paper.characterSumComplex := by sorry

end PolylogExtractors.Verified
