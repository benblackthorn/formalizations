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

/-! # Changed evaluations and the extra output bit

Each change acts separately on the two original inputs. The report marks a repeated argument
before evaluation. The limiting comparison allows a restricted output alphabet and arbitrary
allocation of observation mass.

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

/-- A distribution of complex matrices. Every matrix obeys the rank bound,
and at each entry the failure probability is at most ε. -/
@[expose] def EntryRank {U V : Type} (F : U → V → ℝ) (r : ℕ) (ε : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (p : Ω → ℝ) (M : Ω → Matrix U V ℂ),
    (∀ ω, 0 ≤ p ω) ∧ (∑ ω, p ω) = 1 ∧ (∀ ω, (M ω).rank ≤ r) ∧
    ∀ x y, (∑ ω, if M ω x y = (F x y : ℂ) then 0 else p ω) ≤ ε

/-- Pointwise complex probabilistic rank at error one third.
    The random matrices need not be signs when a prediction fails. -/
@[expose] def Low {X Y : Type} (f : X → Y → ℝ) (ρ : ℕ) : Prop :=
  EntryRank f (2^ρ) (1/3)

/-- A sign, with the event represented by the value one. -/
@[expose] def sign (p : Prop) : ℝ := if p then 1 else -1

/-- All level sets of the single observation may have different predictors. -/
@[expose] def Allowed {X Y : Type} {u : ℕ} (A : X → Y → Word u) (ρ : ℕ) : Prop :=
  ∀ i, Low (fun x y => sign (A x y = i)) ρ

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

/-- A Poisson mass, including mean zero. -/
@[expose] def pois (z : ℝ) (i : ℕ) : ℝ :=
  Real.exp (-z) * z ^ i / i.factorial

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

/-- Each comparison retains one input, the observation on the original pair,
    and the actual reports, with the same changes and observation in both laws. -/
@[expose] def changeError {n t l u : ℕ} (mode : Mode)
    (p q : Word n → ℝ) (A : Word n → Word n → Word u)
    (f g : Changes n t) (F : Word n × Word n → Word l) : ℝ :=
  let out := fun x y => F (read mode x y)
  let T := reports mode f g F
  max (distance p q (fun _ _ => 1) (fun x y => (x,A x y,T x y)) out)
      (distance p q (fun _ _ => 1) (fun x y => (y,A x y,T x y)) out)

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

/-- Normalized expected excess over the reference share, evaluated by
    summing the negative part and adding the difference of means. -/
@[expose] def excess (ρ μ : ℝ) : ℝ :=
  1-ρ + ∑ j ∈ Finset.range (⌊ρ*μ⌋₊+1), pos (ρ - j/μ) * pois μ j

/-- The alphabet factor for a maximum image over columns. -/
@[expose] def letters {n l : ℕ} (mode : Mode) (F : Word n × Word n → Word l) : ℕ :=
  bif mode then Nat.card (Set.range fun z => F (z,0))
  else Finset.univ.sup fun y => Nat.card (Set.range fun x => F (x,y))

/-- A lower bound witnessed by an observation of the first input alone.
    All changes use the same fixed second argument. -/
@[expose] def labelAttack {n l : ℕ} (mode : Mode) (F : Word n × Word n → Word l)
    (k t u : ℕ) (bound : ℝ) : Prop :=
  ∃ p q, Source p k ∧ Source q k ∧
    ∃ a : Word n → Word u, Allowed (fun x (_ : Word n) => a x) 0 ∧
    ∃ (f : Changes n t) (y₀ : Word n),
      bound ≤ changeError mode p q (fun x _ => a x) f (fun _ _ => y₀) F

/-- The labels combine u observed bits with t letters from a maximum image. -/
@[expose] def RandomLabels : Prop :=
  ∀ (mode : Mode) (n k t l u : ℕ), 0 < n → k ≤ n → 1 ≤ t →
    ∀ F : Word n × Word n → Word l,
      let K := (2:ℝ)^k
      let M := (letters mode F : ℝ)
      let J := (2:ℝ)^u * M^t
      let θ := M / (2:ℝ)^l
      let μ := K / (M*J)
      labelAttack mode F k t u
        (excess θ μ - 1/J - Real.sqrt (J/K)/2 - t*(2/(2:ℝ)^n))

/-- The reserved-list step of the converse. Exclude one report list at every
    observation value. The remaining count H makes B*M*H integral even at b = 1. -/
@[expose] def ReservedLabels : Prop :=
  ∀ (mode : Mode) (n k t l u b : ℕ), 0 < n → k ≤ n → 1 ≤ t → 1 ≤ b →
    ∀ F : Word n × Word n → Word l, 2 ≤ letters mode F →
      let K := (2:ℝ)^k
      let M := (letters mode F : ℝ)
      let J := (2:ℝ)^u * M^t
      let H := J - (2:ℝ)^u
      let θ := M / (2:ℝ)^l
      let ε := 1/(2:ℝ)^b
      let B := 1/(8*ε^2)
      let p := B*M*H/K
      B*M*J ≤ K → labelAttack mode F k t u
        (1-θ + p*(excess θ B - (1-θ) - 1/H/2 - Real.sqrt (1/(B*M))/2) - t/(2:ℝ)^n)

/-- The strict numerical gap in the random-label estimate. -/
@[expose] def ExcessMargin : Prop :=
  ∀ (b : ℕ), 1 ≤ b →
    let ε := 1/(2:ℝ)^b
    let t₀ : ℕ := if b = 1 then 1 else 2^b
    ∀ ρ μ : ℝ, 1-ε ≤ ρ → ρ ≤ 1 → 0 < μ →
      μ ≤ (1/(8*ε^2)) / ρ^(t₀+1) → (101/100)*ε < excess ρ μ

/-- Bounded real weights on one input. -/
@[expose] def Weight {X : Type} (u : X → ℝ) : Prop := ∀ x, |u x| ≤ 1

/-- Uniform mass on binary words. -/
@[expose] def fair (n : ℕ) : Word n → ℝ := fun _ => 1 / (2 : ℝ)^n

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

/-- Ordered numerical arguments for constructing the seed. -/
@[expose] def Seed.args (p : Seed) := [p.n,p.k,p.a,p.d,p.R,p.ρ]

/-- Uniform average, including all cells of zero count. -/
@[expose] def avg {X : Type} [Fintype X] (f : X → ℝ) : ℝ :=
  (∑ x, f x) / (Fintype.card X : ℝ)

end PolylogExtractors

namespace PolylogExtractors
open Classical Finset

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

/-- The two alternatives defining the rate cost of Section 1.
The denominator in the second alternative has been cleared. -/
@[expose] def sufficient (A₀ n k ρ cost : ℕ) : Prop :=
  1 ≤ k ∧ (cost * (ρ + scale n ^ 2)^2 ≤ k ∨
    cost * (ρ + 1)^2 * n^A₀ ≤ k * k^A₀)

/-- Entropy cost before applying the rank and rate factors. -/
@[expose] def Seed.price (p : Seed) : ℕ :=
  (scale p.n + p.a + p.d) * (p.R+1)^4 * Nat.clog 2 (2*(p.R+1))

/-- Seed parameters satisfying one of the two entropy bounds. -/
abbrev JointCases (A₀ C : ℕ) :=
  {p : Seed // 1 ≤ p.n ∧ 1 ≤ p.a ∧ 1 ≤ p.d ∧ p.k ≤ p.n ∧
    sufficient A₀ p.n p.k p.ρ (C * p.price)}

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

/-- Theorem 2.1. The program receives numerical parameters and the
input sum. In particular it has no access to the product test. -/
@[expose] def JointSeed (A₀ : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∃ G : (i : JointCases A₀ C) → Word i.val.n → Word i.val.d,
    (∀ i : JointCases A₀ C, i.val.joint (G i)) ∧
    Program (fun z : (i : JointCases A₀ C) × Word i.val.n => z.1.val.n)
      (fun z => registers (z.1.val.args ++ [number z.2])) (fun z => number (G z.1 z.2))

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

namespace PolylogExtractors.ChangeCurve
open Classical Finset

/-- The positive part missing from a Poisson cell of mean z. -/
@[expose] def deficit (θ z : ℝ) := z * (excess θ z - (1-θ))

/-- Probability laws supported on two means. The slack constraint permits a smaller mean. -/
@[expose] def values (θ a : ℝ) : Set ℝ :=
  {r | ∃ w x y : ℝ, 0 ≤ w ∧ w ≤ 1 ∧ 0 ≤ x ∧ 0 ≤ y ∧ w*x+(1-w)*y ≤ a ∧
    r = w*deficit θ x + (1-w)*deficit θ y}

/-- Supremum over the admissible mixtures of means. -/
@[expose] def hull (θ a : ℝ) := sSup (values θ a)

/-- Error at a prescribed fraction of used letters and its adjusted cell load. -/
@[expose] def cost (t : ℕ) (Λ θ : ℝ) :=
  let μ := Λ / θ^(t+1)
  1-θ + hull θ μ / μ

/-- Infimum of the limiting error over positive alphabet fractions up to one. -/
@[expose] def limitValue (t : ℕ) (Λ : ℝ) :=
  sInf (cost t Λ '' Set.Ioc 0 1)

/-- Input size, entropy, report count, observation width, rank cost and output length. -/
structure Case where
  /-- Bit length of each of the two inputs. -/
  n : ℕ
  /-- Common min-entropy threshold before the joint observation. -/
  k : ℕ
  /-- Number of changed evaluations reported alongside the original output. -/
  t : ℕ
  /-- Bit length of the joint observation on the original pair. -/
  obs : ℕ
  /-- Rank parameter for probabilistic tests of individual observation levels. -/
  ρ : ℕ
  /-- Bits returned by each original or changed evaluation. -/
  l : ℕ

namespace Case

/-- Average load before restricting the alphabet. -/
@[expose] def ratio (p : Case) : ℝ :=
  2^p.k / (2^p.obs * (2^p.l)^(p.t+1))

/-- A candidate extractor on the two input words. -/
abbrev Map (p : Case) := Word p.n × Word p.n → Word p.l

/-- Both disclosures and every admissible level test use one and the same map. -/
@[expose] def protects (p : Case) (mode : Mode) (F : p.Map) (r : ℝ) : Prop :=
  ∀ μ ν, Source μ p.k → Source ν p.k →
    ∀ A : Word p.n → Word p.n → Word p.obs, Observed A p.ρ →
    ∀ f g : Changes p.n p.t, changeError mode μ ν A f g F ≤ r

/-- Least worst-case error at the prescribed length. -/
@[expose] def optimum (p : Case) (mode : Mode) : ℝ :=
  sInf {r | ∃ F, p.protects mode F r}

/-- Positive input size and report count, with entropy at most the input size. -/
@[expose] def Valid (p : Case) : Prop := 0 < p.n ∧ p.k ≤ p.n ∧ 0 < p.t

/-- Joint cost of specifying the scale, the observation and the rank bound. -/
@[expose] def P (p : Case) := 20 + Nat.clog 2 (4*p.n) + p.obs + p.ρ

/-- Rank cost plus the squared logarithmic scale. -/
@[expose] def Q (p : Case) := p.ρ + (scale p.n)^2

/-- Numerical parameters in the order read by the evaluator. -/
@[expose] def args (p : Case) := [p.n,p.k,p.t,p.obs,p.ρ,p.l]

end Case

end PolylogExtractors.ChangeCurve

namespace PolylogExtractors.JointChanges
open Classical Finset

/-- Smaller of the logarithmic and rounded inverse-rate costs. -/
@[expose] def rate (A : ℕ) (v : ListCase) :=
  min ((v.ρ + scale v.n ^ 2)^2)
    (((v.ρ+1)^2 * ((v.t+1)*v.n)^A + v.k^A - 1) / v.k^A)

/-- Entropy threshold before the absolute constant is applied. -/
@[expose] def price (A : ℕ) (v : ListCase) :=
  let N := v.t+1
  let R := rate A v
  (scale v.n + v.b + v.obs) * N^6 * Nat.clog 2 (2*N) * R *
    (1 + Nat.clog 2 (2+N*R))

/-- Feasible report parameters satisfying the entropy threshold. -/
@[expose] def Valid (A C : ℕ) (v : ListCase) : Prop :=
  1 ≤ v.n ∧ 1 ≤ v.k ∧ v.k ≤ v.n ∧ 1 ≤ v.b ∧ 1 ≤ v.t ∧ C * price A v ≤ v.k

/-- The full input domain for one uniform construction. -/
abbrev Domain (A C : ℕ) := {v : ListCase // Valid A C v}

/-- The comparison holds for every product source, observation and list of changes. -/
@[expose] def secure (v : ListCase) (mode : Mode) {l : ℕ}
    (F : Word v.n × Word v.n → Word l) : Prop :=
  ∀ μ ν, Source μ v.k → Source ν v.k →
    ∀ A : Word v.n → Word v.n → Word v.obs, Observed A v.ρ →
    ∀ f g : Changes v.n v.t, changeError mode μ ν A f g F ≤ v.eps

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

/-- One deterministic program per mode and length. Both disclosures
and every observation and change use this same map. -/
@[expose] def Construction (A : ℕ) : Prop :=
  ∃ C C₁ : ℕ, 1 ≤ C ∧ 1 ≤ C₁ ∧ ∀ mode : Mode,
    Construct (fun i : Domain A C => i.val.n)
      (fun i => i.val.m) (fun i => i.val.args)
      (fun i F => secure i.val mode F ∧ i.val.onto mode F ∧
        (Plan.mk i.val mode C₁).alphabet false F) ∧
    Construct (fun i : {v : ListCase // Valid A C v ∧ v.second} => i.val.n)
      (fun i => i.val.m+1) (fun i => i.val.args)
      (fun i F => secure i.val mode F ∧ (Plan.mk i.val mode C₁).alphabet true F)

end PolylogExtractors.JointChanges

namespace PolylogExtractors.JointCells
open Classical

/-- Problem instances in the general entropy range for the moment comparison. -/
abbrev Domain (A C : ℕ) :=
  {p : CellCase // 1 ≤ p.n ∧ p.k₁ ≤ p.n ∧ p.k₂ ≤ p.n ∧ 4 ≤ p.H ∧ 4 ∣ p.H ∧
    sufficient A p.n p.small p.ρ
      (C * (p.H^6 * Nat.clog 2 (2*p.H) * (scale p.n + p.u + p.r)))}

/-- An observation on the two support indices. -/
abbrev Obs (p : CellCase) := Word p.k₁ → Word p.k₂ → Word p.u

/-- An evaluator at the length for this problem and loss. -/
abbrev Output (p : CellCase) (m : Mode) := Word p.n × Word p.n → Word (p.length m p.r)

/-- Average cell size before conditioning on the observation. -/
abbrev load (p : CellCase) : ℝ := 2^p.r

/-- Tolerance for the factorial moments. -/
abbrev ε (p : CellCase) : ℝ := 1/2^p.precision
variable {p : CellCase} {m : Mode}

/-- Average positive shortfall of the cell counts, divided by the load. -/
@[expose] def deficit (A : Obs p) (Z : p.Trial m → ℕ) : ℝ :=
  avg (fun z => pos (CellTable.target p m A z - Z z)) / load p

/-- Uniform trials, including every empty observation class. -/
structure Law (p : CellCase) (m : Mode) (A : Obs p)
    (Z : p.Trial m → ℕ) (keep : p.Trial m → Prop) : Prop where
  bad : avg (fun z => if keep z then (0:ℝ) else 1) ≤ ε p
  discarded : avg (fun z => if keep z then 0 else
    pos (CellTable.target p m A z - Z z)) / load p ≤ ε p
  moment : ∀ j : ℕ, j ≤ p.H → ∀ w : p.Row m → ℝ, Weight w →
    |avg (fun z : p.Trial m => if keep z then
      w z.1 * (((Z z).descFactorial j : ℝ) - CellTable.target p m A z ^ j) else 0)| ≤ ε p

/-- A numerical distance presented by the observed counts and their moments. -/
@[expose] def Represents (p : CellCase) (m : Mode) (A : Obs p) (d : ℝ) : Prop :=
  ∃ (Z : p.Trial m → ℕ) (keep : p.Trial m → Prop), Law p m A Z keep ∧ d = deficit A Z

/-- The observation with equally sized support indices exchanged. -/
@[expose] def reverse (e : p.k₁ = p.k₂) (A : Obs p) : Obs p :=
  fun x y => A (e.symm ▸ y) (e ▸ x)

/-- In the second comparison the support labels are swapped, keeping F unchanged. -/
@[expose] def Works (p : CellCase) (m : Mode) (F : Output p m) : Prop :=
  ∀ (X : Word p.k₁ ↪ Word p.n) (Y : Word p.k₂ ↪ Word p.n)
    (A : Obs p), Observed A p.ρ →
    let out := fun x y => F (read m (X x) (Y y))
    Represents p m A
      (distance (fair p.k₁) (fair p.k₂) (fun _ _ => 1) (fun x y => (p.tag m y,A x y)) out) ∧
    (m = .sum → ∀ e : p.k₁ = p.k₂, Represents p m (reverse e A)
      (distance (fair p.k₁) (fair p.k₂) (fun _ _ => 1) (fun x y => (x,A x y)) out))

/-- A single evaluator for each mode satisfying the cell comparison. -/
@[expose] def Construction (A : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ m : Mode,
    Construct (fun i : Domain A C => i.val.n)
      (fun i => i.val.length m i.val.r)
      (fun i => i.val.args ++ [i.val.r,i.val.H])
      (fun i F => i.val.u+i.val.r ≤ i.val.small ∧ Works i.val m F)

end PolylogExtractors.JointCells

namespace PolylogExtractors.JointChanges
open Classical Finset
variable {A : ℕ}

/-- Upper limits on output length, including conditions ruling out the extra bit. -/
@[expose] def Bounds (A : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ (v : ListCase) (mode : Mode), Valid A C v →
    ∀ l : ℕ, ∀ F : Word v.n × Word v.n → Word l, secure v mode F →
      l ≤ v.m + 1 ∧ (v.first ∨ v.blocked ∨ v.onto mode F → l ≤ v.m) ∧
        (v.t = 1 ∨ 2 ≤ v.b ∧ v.t ≤ 2^v.b → l ≤ v.m)

end PolylogExtractors.JointChanges

namespace PolylogExtractors.ChangeCurve
open Classical Finset

/-- Admissible evaluation calls in one input mode. -/
abbrev Requests (D : Mode → Case → Prop) (m : Mode) :=
  (p : {p // D m p}) × Word p.val.n × Word p.val.n

/-- A single program per mode works on the entire specified domain. -/
@[expose] def Uniform (D : Mode → Case → Prop) (G : (m : Mode) → (p : Case) → p.Map) :=
  ∀ m, Program (fun z : Requests D m => z.1.val.n)
    (fun z => registers (z.1.val.args ++ [number z.2.1,number z.2.2]))
    (fun z => number (G m z.1.val z.2))

end PolylogExtractors.ChangeCurve

namespace PolylogExtractors.ChangeCurve
open Classical Finset

/-- The construction attains length `n` at error one half. Any map meeting this target
at length `p.l` must have `p.l ≤ n`. The statement `Paper.extraBit` lets `p.l` vary. -/
@[expose] def Exact (D : Mode → Case → Prop) (G : (b : Mode) → (p : Case) → p.Map)
    (p : Case) (n : ℕ) (b : Mode) :=
  let q := {p with l := n}
  D b q ∧ q.protects b (G b q) (1/2) ∧
  ∀ F, p.protects b F (1/2) → p.l ≤ n

end PolylogExtractors.ChangeCurve

namespace PolylogExtractors.Paper
open Classical Finset

/-- A common exponent for the seed, moments, list sizes and converse bounds. -/
@[expose] def changes : Prop :=
  ∃ A, 1 ≤ A ∧ JointSeed A ∧ JointCells.Construction A ∧
    JointChanges.Construction A ∧ JointChanges.Bounds A

/-- Both output lengths, the common alphabet and the converse criteria. -/
@[expose] def rounding : Prop :=
  ∃ A, 1 ≤ A ∧ JointChanges.Construction A ∧ JointChanges.Bounds A

/-- Random labels on the reports. -/
@[expose] def labels : Prop :=
  RandomLabels

/-- Quantitative excess at the last bit. -/
@[expose] def margin : Prop :=
  ExcessMargin

/-- The reserved-label comparison. -/
@[expose] def reserved : Prop :=
  ReservedLabels

open ChangeCurve in
/-- A single explicit family and the limiting error with reports. -/
@[expose] def curve : Prop :=
  ∃ (D : Mode → Case → Prop) (G : (m : Mode) → (p : Case) → p.Map),
      Uniform D G ∧ ∀ (t : ℕ) (Λ ε : ℝ), 0 < Λ → 0 < ε →
      ∃ B : ℕ, ∀ (p : Case) (mode : Mode), p.Valid → p.t = t → p.ratio = Λ →
        B*p.P^5*p.Q^4*(Nat.clog 2 p.P)^5 ≤ p.k →
          D mode p ∧ limitValue t Λ - ε ≤ p.optimum mode ∧
          p.protects mode (G mode p) (limitValue t Λ + ε)

open ChangeCurve in
/-- Exact rounding with reports at error one half. -/
@[expose] def extraBit : Prop :=
  ∃ (D : Mode → Case → Prop) (G : (b : Mode) → (p : Case) → p.Map),
      Uniform D G ∧ ∀ t : ℕ, 0 < t →
      ∃ B : ℕ, ∀ (p : Case) (m r : ℕ), p.Valid → p.t = t → r ≤ t →
        p.k = p.obs + m*(t+1)+r →
        B*p.P^5*p.Q^4*(Nat.clog 2 p.P)^5 ≤ p.k →
        ∀ b, Exact D G p (m + if t+2 ≤ 2^r then 1 else 0) b

open ChangeCurve in
/-- The one-half converse under the weaker linear cost. -/
@[expose] def exactHalf : Prop :=
  ∀ {t r : ℕ} (_ : 0 < t) (_ : r ≤ t),
    ∃ C : ℕ, ∀ (p : Case) (m : ℕ), p.Valid → p.t = t →
      p.k = p.obs + m*(t+1)+r → C*p.P ≤ p.k →
      ∀ mode F, p.protects mode F (1/2) → p.l ≤ m + if t+2 ≤ 2^r then 1 else 0

end PolylogExtractors.Paper

namespace PolylogExtractors.Verified

/-- Theorem 1.3 (`thm:changes`). One exponent suffices for the seed, cells, changed
evaluations and matching converse in the stated cases. -/
theorem changes : Paper.changes := by sorry

/-- Theorem 12.1 (`thm:round`). Length can increase by at most one bit. The alphabet conditions
decide the stated cases. -/
theorem rounding : Paper.rounding := by sorry

/-- Lemma 12.2 (`labels`). Random report labels give a Poisson lower bound for the error. -/
theorem labels : Paper.labels := by sorry

/-- Lemma 12.3 (`constant`). The Poisson comparison exceeds the permitted error throughout the
stated range. -/
theorem margin : Paper.margin := by sorry

/-- §12 (`sec:reports`). Reserving a single report list yields the refined lower bound. -/
theorem reserved : Paper.reserved := by sorry

/-- Theorem 16.1 (`thm:curve`). One uniform family attains the limiting error for each fixed report
count and load. -/
theorem curve : Paper.curve := by sorry

/-- Corollary 16.2 (`cor:half`). The remainder determines whether a final bit fits at error one
half. -/
theorem extraBit : Paper.extraBit := by sorry

/-- Corollary 16.2 (`cor:half`). The converse at one half holds already under a linear entropy cost.
-/
theorem exactHalf : Paper.exactHalf := by sorry

end PolylogExtractors.Verified
