module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Optimal output length and error

The input is either a pair of independent words or their binary sum. The length loss r encodes an
error with square 2 to the power −(r+2). The two alternatives for the entropy bound apply to the
same program. The comparison includes the finite population correction, the limiting Poisson law
and the boundary at error one half.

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

/-- Observations of only the first or only the second argument. -/
@[expose] def Separate {X Y : Type} {u : ℕ} (A : X → Y → Word u) : Prop :=
  (∃ f : X → Word u, ∀ x y, A x y = f x) ∨
  (∃ g : Y → Word u, ∀ x y, A x y = g y)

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

/-- In the sum problem both possible disclosures are required. -/
@[expose] def error {n m u : ℕ} (mode : Mode)
    (p q : Word n → ℝ) (A : Word n → Word n → Word u)
    (out : Word n → Word n → Word m) : ℝ :=
  bif mode then
    max (distance p q (fun _ _ => 1) (fun x y => (x,A x y)) out)
      (distance p q (fun _ _ => 1) (fun x y => (y,A x y)) out)
  else distance p q (fun _ _ => 1) A out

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

/-- Expected positive deficit of a Poisson count.
    All terms beyond the displayed finite range vanish. -/
@[expose] def loss (z : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (⌊z⌋₊ + 1), pos (z - i) * pois z i

/-- Allocation of a prescribed total mean over the observation values. -/
@[expose] def Feasible {J : ℕ} (lam : ℝ) (z : Fin J → ℝ) : Prop :=
  (∀ i, 0 ≤ z i) ∧ (∑ i, z i) = J * lam

/-- The normalized sum of deficits. -/
@[expose] def objective {J : ℕ} (lam : ℝ) (z : Fin J → ℝ) : ℝ :=
  (∑ i, loss (z i)) / (J * lam)

/-- The optimized Poisson deficit for J cells of average mean lam. -/
@[expose] def psi (J : ℕ) (lam : ℝ) : ℝ :=
  sSup {v | ∃ z : Fin J → ℝ, Feasible lam z ∧ v = objective lam z}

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

namespace Disclosure

/-- Dimension passed to the sum construction. -/
@[expose] def ambient (b : Mode) (n : ℕ) := bif b then n else n+n

end Disclosure

/-- An optimizing vector with a prescribed average. -/
@[expose] def Optimum {J : ℕ} (lam : ℝ) (z : Fin J → ℝ) : Prop :=
  Feasible lam z ∧ objective lam z = psi J lam

/-- At zero extra loss the optimum for two levels and the smaller proportion. -/
@[expose] def OneBit : Prop :=
  psi 1 1 = 1 / Real.exp 1 ∧ 40634/100000 < psi 2 1 ∧ psi 2 1 < 40635/100000 ∧
    ∀ z : Fin 2 → ℝ, Optimum 1 z →
      let x := min (z 0) (z 1)
      6106169/10000000 < x ∧ x < 6106170/10000000 ∧
      30530/100000 < x / 2 ∧ x / 2 < 30532/100000

/-- Uniform average, including all cells of zero count. -/
@[expose] def avg {X : Type} [Fintype X] (f : X → ℝ) : ℝ :=
  (∑ x, f x) / (Fintype.card X : ℝ)

/-- Input length before extraction. -/
@[expose] def capacity (n : ℕ) (m : Mode) := Disclosure.ambient m n

/-- The output determines the pair, or determines the unknown summand
    once either summand is given. The latter condition also makes sense
    for a competitor with separate access to the inputs. -/
@[expose] def Reveals {n m : ℕ} (mode : Mode) (F : Word n → Word n → Word m) : Prop :=
  bif mode then (∀ x, Function.Injective (F x)) ∧ ∀ y, Function.Injective (fun x => F x y)
  else Function.Injective (Function.uncurry F)

end PolylogExtractors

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

/-- The two alternatives defining the rate cost of Section 1.
The denominator in the second alternative has been cleared. -/
@[expose] def sufficient (A₀ n k ρ cost : ℕ) : Prop :=
  1 ≤ k ∧ (cost * (ρ + scale n ^ 2)^2 ≤ k ∨
    cost * (ρ + 1)^2 * n^A₀ ≤ k * k^A₀)

end PolylogExtractors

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

namespace PolylogExtractors.Highest
open Classical Finset
variable {n k l m u ρ : ℕ}

/-- In a sum, disclose the second source. At equal thresholds use
the same function when disclosing the first source instead. -/
@[expose] def secure (p : Context) (mode : Mode) (ε : ℝ)
    (F : Word p.n × Word p.n → Word m) :=
  ∀ (μ ν : Word p.n → ℝ) (A : Word p.n → Word p.n → Word p.u),
    Source μ p.k₁ → Source ν p.k₂ → Observed A p.ρ →
    let out := fun x y => F (read mode x y)
    bif mode then
      distance μ ν (fun _ _ => 1) (fun x y => (y,A x y)) out ≤ ε ∧
      (p.k₁ = p.k₂ → distance μ ν (fun _ _ => 1) (fun x y => (x,A x y)) out ≤ ε)
    else distance μ ν (fun _ _ => 1) A out ≤ ε

end PolylogExtractors.Highest

namespace PolylogExtractors.JointCells
open Classical

/-- An observation on the two support indices. -/
abbrev Obs (p : CellCase) := Word p.k₁ → Word p.k₂ → Word p.u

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
open Classical Finset

namespace Context

/-- The deficit after disclosing the observation, in bits. -/
@[expose] def lack (p : Context) (mode : Mode) :=
  Disclosure.ambient mode p.n - p.available mode + p.u

/-- Except at error one half or zero deficit, the number of bits
in addition to the ordinary length. Here r denotes twice the error
exponent minus two. -/
@[expose] def bonus (p : Context) (mode : Mode) (r : ℕ) : ℕ :=
  let q := p.lack mode
  if q = 1 then
    if p.u = 0 ∧ r = 2 ∧ (mode = .pair ∨ p.k₂ = p.n) then 2 else 1
  else if q = 2 ∧ (p.u = 0 ∨ 3 ≤ r) then 1
  else if q = 3 ∧ p.u = 0 ∧ r = 1 then 1
  else 0

/-- Full output length including all boundary adjustments. -/
@[expose] def optimalBits (p : Context) (mode : Mode) (r : ℕ) : ℕ :=
  if r = 0 then p.length mode r + if p.lack mode ≤ 1 then 1 else 0
  else if p.lack mode = 0 then Disclosure.ambient mode p.n
  else p.length mode r + p.bonus mode r

end Context

end PolylogExtractors

namespace PolylogExtractors.Harvest.Parity
open Classical Finset
variable {H i : ℕ}

/-- Mass at i for the count of heads in 2H independent fair tosses. -/
@[expose] def original (H i : ℕ) : ℝ := ((2*H).choose i : ℝ) / 2^(2*H)

/-- The same count conditioned to be odd. -/
@[expose] def oddLaw (H i : ℕ) : ℝ := if Odd i then 2*original H i else 0

end PolylogExtractors.Harvest.Parity

namespace PolylogExtractors.Maximum
open Classical Finset

/-- r=2b−2. -/
structure Goal extends Context where
  /-- Output loss parameter equal to twice the error exponent minus two. -/
  r : ℕ

/-- The evaluator receives the context followed by the loss parameter. -/
@[expose] def Goal.data (p : Goal) := p.args ++ [p.r]

/-- Range in which at least one of the two entropy bounds holds. -/
@[expose] def Goal.standard (p : Goal) (A C : ℕ) (m : Mode) : Prop :=
  1 ≤ p.n ∧ p.k₁ ≤ p.n ∧ p.k₂ ≤ p.n ∧
    (sufficient A p.n p.small p.ρ (C*(scale p.n+p.u+p.r)) ∨
      C * ((p.ρ+1)^2*(scale p.n + p.lack m + p.r)) ≤ p.small)

/-- The input domain of the corresponding uniform algorithm. -/
abbrev Cases (A C : ℕ) (m : Mode) := {p : Goal // p.standard A C m}

/-- The permitted squared error is 2 to the power −(r+2). -/
@[expose] def withError {n : ℕ} (p : Goal) (m : Mode)
    (F : Word p.n × Word p.n → Word n) : Prop :=
  ∀ ε : ℝ, 0 ≤ ε → (2:ℝ)^(p.r+2)*ε^2 = 1 → Highest.secure p.toContext m ε F

/-- Output without the finite-size bonus. -/
@[expose] def Ordinary (A : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ m : Mode,
    Construct (fun i : Cases A C m => i.val.n)
      (fun i => i.val.length m i.val.r)
      (fun i => i.val.data) (fun i F => i.val.u+i.val.r+24 ≤ i.val.small ∧ withError i.val m F)

/-- The same threshold, at the largest possible length. -/
@[expose] def Longest (A : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ m : Mode,
    Construct (fun i : Cases A C m => i.val.n)
      (fun i => i.val.optimalBits m i.val.r)
      (fun i => i.val.data) (fun i F => i.val.u+i.val.r+24 ≤ i.val.small ∧ withError i.val m F)

end PolylogExtractors.Maximum

namespace PolylogExtractors.Harvest.Parity
open Classical Finset
variable {H : ℕ}

/-- Expected shortfall from H under the odd count law. -/
abbrev conditionedLoss (H : ℕ) :=
  ∑ i ∈ range (2*H+1), pos ((H:ℝ)-i)*oddLaw H i

end PolylogExtractors.Harvest.Parity

namespace PolylogExtractors.Bin
open Classical Finset
open Real Filter Topology
variable {R J m : ℕ} {z : Fin J → ℝ}

/-- Two arguments on opposite sides of the mean with a common derivative. -/
@[expose] def Touch (f : ℝ → ℝ) (a q x y : ℝ) : Prop :=
  a-1 < x ∧ x < a ∧ a < y ∧ y < a+1 ∧ q*x+(1-q)*y=a ∧ deriv f x = deriv f y

end PolylogExtractors.Bin

namespace PolylogExtractors.Bin
open Classical Finset
open Real Filter Topology
variable {R J m : ℕ} {z : Fin J → ℝ}

/-- With at least two classes, optimizers use two values, unique at fixed proportions. -/
@[expose] def Form (f : ℝ → ℝ) (J : ℕ) (a L : ℝ) : Prop :=
  2 ≤ J → ∀ z : Fin J → ℝ, Feasible a z → (∑ i, f (z i)) / (J*a) = L →
    ∃ x y : ℝ, Set.range z = {x,y} ∧
      let q := (Nat.card {i // z i = x} : ℝ) / J
      Touch f a q x y ∧ ∀ x' y' : ℝ, Touch f a q x' y' → x' = x ∧ y' = y

/-- Replacing the distant tail by a square root bound preserves the maximum. -/
@[expose] def Trim (f : ℝ → ℝ) (J : ℕ) (a L : ℝ) : Prop :=
  ∀ b : ℝ, 16*a ≤ b →
    let val := fun z : Fin J → ℝ => (∑ i, if b < z i then √(z i)/2 else f (z i)) / (J*a)
    (∃ z, Feasible a z ∧ val z = L) ∧ (∀ z, Feasible a z → val z ≤ L)

end PolylogExtractors.Bin

namespace PolylogExtractors.Bin
open Classical Finset
open Real Filter Topology
variable {R J m : ℕ} {z : Fin J → ℝ}

/-- Contact equations, tail bounds and the comparison between the two optima. -/
@[expose] def BothLaws : Prop :=
  ∀ J m : ℕ, 0 < J → 1 ≤ m →
    (∃ z : Fin J → ℝ, Optimum m z) ∧ Form loss J m (psi J m) ∧
    Trim loss J m (psi J m) ∧ psi J m ≤ 1 / √(2 * exp 1 * m) ∧
    ∀ R : ℕ, J*(m:ℝ) ≤ R →
      (∃ z : Fin J → ℝ, Feasible m z ∧ binObjective R m z = phi R J m) ∧
      Form (binLoss R) J m (phi R J m) ∧
      (128*(m:ℝ) ≤ R → Trim (binLoss R) J m (phi R J m)) ∧
      (1-((m:ℝ)+1)/R) * psi J m ≤ phi R J m ∧ phi R J m ≤ psi J m

end PolylogExtractors.Bin

namespace PolylogExtractors.Recovery
open Classical Finset
variable {m : Mode} {p : Context} {l : ℕ} {F : Word p.n → Word p.n → Word l}

/-- Both entropy bounds fit and exceed the observation width. -/
@[expose] def Range (p : Context) :=
  p.k₁ ≤ p.n ∧ p.k₂ ≤ p.n ∧ p.u < p.small

/-- At different thresholds, only the second summand is disclosed. -/
@[expose] def recover (p : Context) (m : Mode) {l : ℕ}
    (F : Word p.n → Word p.n → Word l) : Prop :=
  if m = .sum ∧ p.k₁ ≠ p.k₂ then ∀ y, Function.Injective (fun x => F x y)
  else Reveals m F

/-- Comparison error with the disclosures required in the recovery problem. -/
@[expose] def loss (p : Context) (m : Mode) {l : ℕ}
    (μ ν : Word p.n → ℝ) (A : Word p.n → Word p.n → Word p.u)
    (F : Word p.n → Word p.n → Word l) :=
  if m = .sum ∧ p.k₁ ≠ p.k₂ then
    distance μ ν (fun _ _ => 1) (fun x y => (y,A x y)) F
  else error m μ ν A F

/-- Instances in which one extra bit suffices to hold a recoverable output. -/
abbrev Feasible (m : Mode) :=
  {p : Context // Range p ∧ capacity p.n m ≤ p.available m + 1 - p.u}

/-- Uniform construction with recovery in the feasible range. -/
@[expose] def Copy (m : Mode) : Prop :=
  Construct (fun i : Feasible m => i.val.n)
    (fun i => i.val.available m + 1 - i.val.u)
    (fun i => [i.val.n,i.val.k₁,i.val.k₂,i.val.u])
    (fun _ F => Reveals m (fun x y => F (read m x y)))

/-- Recovery characterizes the extra bit at error one half. -/
@[expose] def Criterion : Prop :=
  ∀ m : Mode, Copy m ∧
    ∀ (p : Context) (l : ℕ) (F : Word p.n → Word p.n → Word l),
      Range p → p.available m < l+p.u →
      let ok := l+p.u = p.available m + 1 ∧ recover p m F
      (ok → capacity p.n m ≤ l ∧ ∀ μ ν, Source μ p.k₁ → Source ν p.k₂ →
        ∀ A : Word p.n → Word p.n → Word p.u, loss p m μ ν A F ≤ 1/2) ∧
      (¬ ok → ∃ μ ν A, Source μ p.k₁ ∧ Source ν p.k₂ ∧ Separate A ∧ Observed A 0 ∧
        1/2 < loss p m μ ν A F)

end PolylogExtractors.Recovery

namespace PolylogExtractors.Shortfall
open Classical Finset
variable {n m u R : ℕ}

/-- Distance from uniform given the observation and, for a sum, the second input. -/
@[expose] def adv (mode : Mode) (μ ν : Word n → ℝ) (A : Word n → Word n → Word u)
    (F : Word n → Word n → Word m) :=
  bif mode then distance μ ν (fun _ _ => 1) (fun x y => (y,A x y)) F
  else distance μ ν (fun _ _ => 1) A F

end PolylogExtractors.Shortfall

namespace PolylogExtractors.JointCells
open Classical Finset
open Real
variable {J R L H B : ℕ} {p : CellCase} {m : Mode} {A : Obs p} {a : ℝ}

/-- Finite capacity of a cell. -/
@[expose] def volume (p : CellCase) (m : Mode) :=
  2^(p.toContext.lack m + p.r)

/-- Maximum normalized binomial shortfall over the possible observation classes. -/
@[expose] def Profile (p : CellCase) (m : Mode) :=
  phi (volume p m) (2^p.u) (load p)

/-- Allowed excess over the binomial comparison. -/
@[expose] def fee (sharp : Bool) (H : ℕ) (x : ℝ) :=
  if sharp then 5/2^H else 2400003/((H:ℝ)*√x)

end PolylogExtractors.JointCells

namespace PolylogExtractors.JointCells
open Classical Finset
open Real
variable {J R L H B : ℕ} {p : CellCase} {m : Mode} {A : Obs p} {a : ℝ}

/-- Binary logarithm of the capacity. -/
@[expose] def suffix (p : CellCase) (m : Mode) := p.toContext.lack m + p.r

/-- Precision cost per layer before multiplication by the moment order. -/
@[expose] def bits (p : CellCase) (m : Mode) := 1 + (suffix p m - Nat.log 2 p.H)

/-- Logarithmic number of layers at the effective order. -/
@[expose] def layers (p : CellCase) (m : Mode) :=
  Nat.clog 2 (max 2 (min p.H (volume p m)))

/-- Size term in the cost of the permutation construction. -/
@[expose] def size (p : CellCase) (m : Mode) :=
  scale p.n + p.H * bits p m * layers p m

end PolylogExtractors.JointCells

namespace PolylogExtractors.JointCells
open Classical Finset
open Real
variable {J R L H B : ℕ} {p : CellCase} {m : Mode} {A : Obs p} {a : ℝ}

/-- Entropy threshold for the permutation construction before constant factors. -/
@[expose] def permCost (p : CellCase) (m : Mode) := (p.ρ+1)^2 * size p m

end PolylogExtractors.JointCells

namespace PolylogExtractors.JointCells
open Classical Finset
open Real Highest
variable {A C B n k ρ t s : ℕ} {m : Mode} {p : CellCase}

/-- Basic cost of the general construction before applying the rate estimate. -/
@[expose] def generalCost (p : CellCase) :=
  p.H^6 * Nat.clog 2 (2*p.H) * (scale p.n + p.u + p.r)

/-- Both entropy alternatives for a given order and problem. -/
structure Screen (A C : ℕ) (p : CellCase) (m : Mode) : Prop where
  len : 1 ≤ p.n
  one : p.k₁ ≤ p.n
  two : p.k₂ ≤ p.n
  four : 4 ≤ p.H
  dvd : 4 ∣ p.H
  fits :
    sufficient A p.n p.small p.ρ (C*generalCost p) ∨ C*permCost p m ≤ p.small

/-- Uniform upper bound on the error under either entropy alternative. -/
@[expose] def Curve (A : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ m : Mode,
    let E := {p : CellCase // Screen A C p m}
    Construct (fun i : E => i.val.n)
      (fun i => i.val.length m i.val.r)
      (fun i => i.val.args ++ [i.val.r,i.val.H])
      (fun i F => i.val.u + i.val.r ≤ i.val.small ∧
        ∀ b : Bool, (b = true → min (volume i.val m) (128*2^i.val.r) ≤ i.val.H) →
        secure i.val.toContext m (Profile i.val m + fee b i.val.H (load i.val)) F)

end PolylogExtractors.JointCells

namespace PolylogExtractors.Maximum
open Classical Finset
open Highest
variable {A C : ℕ} {m : Mode} {T P Q : Goal → Prop} {L : Goal → ℕ}

/-- Every longer output fails for some one-sided observation. -/
@[expose] def Impossible : Prop :=
  ∀ (p : Goal) (mode : Mode) (l : ℕ) (ε : ℝ),
    p.k₁ ≤ p.n → p.k₂ ≤ p.n → p.u+p.r+24 ≤ p.small →
    0 ≤ ε → (2:ℝ)^(p.r+2)*ε^2 = 1 → p.optimalBits mode p.r < l →
    ∀ F : Word p.n × Word p.n → Word l,
      ∃ μ ν, ∃ f : Word p.n → Word p.u, Source μ p.k₁ ∧ Source ν p.k₂ ∧
        Observed (fun x (_ : Word p.n) => f x) p.ρ ∧
        ε < Shortfall.adv mode μ ν (fun x _ => f x) (fun x y => F (read mode x y))

end PolylogExtractors.Maximum

namespace PolylogExtractors.JointCells
open Classical Finset
open Real Highest
variable {A C B n k ρ t s : ℕ} {m : Mode} {p : CellCase}

/-- Existence of a map with the specified worst-case error. -/
@[expose] def achieves (p : CellCase) (m : Mode) (ε : ℝ) :=
  ∃ F : Output p m, secure p.toContext m ε F

/-- Infimum of achievable errors at the chosen length. -/
@[expose] def bestError (p : CellCase) (m : Mode) : ℝ :=
  sInf {ε : ℝ | achieves p m ε}

/-- Sampling loss when observing the first input. -/
@[expose] def correction (p : CellCase) (m : Mode) :=
  13*√(load p) * ((2:ℝ)^p.u/2^p.k₁ + if m = .pair then 1/(2:ℝ)^p.k₂ else 0)

/-- Sampling loss for the opposite order in the pair problem. -/
@[expose] def swapped (p : CellCase) :=
  13*√(load p) * ((2:ℝ)^p.u/2^p.k₂ + 1/(2:ℝ)^p.k₁)

end PolylogExtractors.JointCells

namespace PolylogExtractors.JointCells
open Classical Finset
open Real Highest
variable {A C B n k ρ t s : ℕ} {m : Mode} {p : CellCase}

/-- Lower and upper comparisons with the finite population optimum. -/
@[expose] def Bracket (p : CellCase) (m : Mode) : Prop :=
  let E := bestError p m
  Profile p m - correction p m ≤ E ∧
    (m = .pair → Profile p m - swapped p ≤ E) ∧
    E ≤ Profile p m + 2400003/((p.H:ℝ)*√(load p)) ∧
    (min (volume p m) (128*2^p.r) ≤ p.H → E ≤ Profile p m + 5/(2:ℝ)^p.H)

end PolylogExtractors.JointCells

namespace PolylogExtractors.JointCells
open Classical Finset
open Real Highest
variable {A C B n k ρ t s : ℕ} {m : Mode} {p : CellCase}

/-- Uniform construction, finite error bounds and the Poisson limit estimate. -/
@[expose] def ErrorProfileAt (A : ℕ) : Prop :=
  Curve A ∧ ∃ C : ℕ, 1 ≤ C ∧ ∀ (p : CellCase) (m : Mode),
    Screen A C p m → Bracket p m ∧
      ∀ W : ℕ, 1 ≤ W → W ≤ p.H → W ≤ p.toContext.lack m →
        |bestError p m - psi (2^p.u) (load p)| * √(load p) ≤ 2400003 / W

end PolylogExtractors.JointCells

namespace PolylogExtractors.Place

/-- An indexed digit. -/
@[expose] def get (b A i : ℕ) := A / b^i % b

/-- The first m bits of an integer. -/
@[expose] def word (m a : ℕ) : Word m := fun i => (get 2 a i.val : ZMod 2)

end PolylogExtractors.Place

namespace PolylogExtractors.Paper
open Classical Finset

/-- Exact lengths for both problems, including every half-integral boundary. -/
@[expose] def length : Prop :=
  ∃ A, 1 ≤ A ∧ Maximum.Longest A ∧ Maximum.Impossible ∧ Maximum.Ordinary A ∧ JointCells.Curve A

/-- One evaluator gives both ordinary sum extraction and affine extraction. -/
@[expose] def affineSource : Prop :=
  ∃ A C : ℕ, 1 ≤ A ∧ 1 ≤ C ∧
    Construct (fun i : Maximum.Cases A C .sum => i.val.n)
      (fun i => i.val.length .sum i.val.r)
      (fun i => i.val.data) (fun i F =>
        let p := i.val
        p.u+p.r+24 ≤ p.small ∧ Maximum.withError p .sum F ∧
        ∀ (s : Finset (Word p.n)) (V : Submodule (ZMod 2) (Word p.n)) (a : Word p.n),
          (∀ x, x ∈ s ↔ x - a ∈ V) → 2^p.k₁ ≤ s.card → 2^p.k₂ ≤ s.card →
          ∀ ε : ℝ, 0 ≤ ε → (2:ℝ)^(p.r+2)*ε^2 = 1 →
          ∀ T : Word (p.length .sum p.r) → ℝ, (∀ z, 0 ≤ T z ∧ T z ≤ 1) →
          (∑ x, flat s x * T (F (x,0))) - avg T ≤ ε)

/-- Finite minimax error and the limit with simultaneous growth of the parameters. -/
@[expose] def profile : Prop :=
  ∃ A, 1 ≤ A ∧ JointCells.ErrorProfileAt A

open JointCells Real in
/-- Finite population correction, uniform in the number of observed values. -/
@[expose] def population : Prop :=
  ∀ (p : CellCase) (m : Mode),
    0 ≤ psi (2^p.u) (load p) - Profile p m ∧
      psi (2^p.u) (load p) - Profile p m ≤
        1/((2:ℝ)^(p.toContext.lack m)*√(load p))

/-- One observed bit and the location of the unequal optimum. -/
@[expose] def twoClasses : Prop :=
  OneBit

/-- The finite and Poisson optimization laws. -/
@[expose] def levels : Prop :=
  Bin.BothLaws

open Harvest.Parity in
/-- The parity obstruction for truncated moments. -/
@[expose] def parity : Prop :=
  ∀ {H : ℕ} (_ : 2 ≤ H) (_ : Even H),
    (∀ i, 0 ≤ oddLaw H i) ∧ (∑ i ∈ range (2*H+1), oddLaw H i) = 1 ∧
    (∑ i ∈ range (2*H+1), oddLaw H i * i) = H ∧
    (∀ j, j < 2*H → ∑ i ∈ range (2*H+1), oddLaw H i * (i:ℝ)^j =
      ∑ i ∈ range (2*H+1), Sampling.bin (2*H) (1/2) i * (i:ℝ)^j) ∧
    let e := conditionedLoss H / H - binLoss (2*H) H / H
    e = (↑(H-1).centralBinom:ℝ)/(H*2^(2*H)) ∧
      1 / (8*H*Real.sqrt H) ≤ e ∧ e ≤ 1 / (4*H*Real.sqrt H)

open Shortfall in
/-- Lower bound from observation of the first input. -/
@[expose] def lower : Prop :=
  ∀ {p : Context} {mode : Mode} {r : ℕ} (_ : p.k₁ ≤ p.n) (_ : p.k₂ ≤ p.n) (_ : p.u+r ≤ p.small)
    (F : Word p.n → Word p.n → Word (p.length mode r)),
    ∃ μ ν, ∃ f : Word p.n → Word p.u, Source μ p.k₁ ∧ Source ν p.k₂ ∧
      Observed (fun x (_ : Word p.n) => f x) p.ρ ∧
      phi (2^(p.lack mode+r)) (2^p.u) ((2:ℝ)^r) - 13*Real.sqrt ((2:ℝ)^r) *
        (2^p.u/(2:ℝ)^p.k₁ + if mode = .pair then 1/(2:ℝ)^p.k₂ else 0) ≤
        adv mode μ ν (fun x _ => f x) F

open Shortfall in
/-- The other order for pairs. -/
@[expose] def reverse : Prop :=
  ∀ {p : Context} {r : ℕ} (_ : p.k₁ ≤ p.n) (_ : p.k₂ ≤ p.n) (_ : p.u+r ≤ p.small)
    (F : Word p.n → Word p.n → Word (p.length .pair r)),
    ∃ μ ν, ∃ f : Word p.n → Word p.u, Source μ p.k₁ ∧ Source ν p.k₂ ∧
      Observed (fun (_ : Word p.n) y => f y) p.ρ ∧
      phi (2^(p.lack .pair+r)) (2^p.u) ((2:ℝ)^r) - 13*Real.sqrt ((2:ℝ)^r) *
        (2^p.u/(2:ℝ)^p.k₂ + 1/(2:ℝ)^p.k₁) ≤
        adv .pair μ ν (fun _ y => f y) F

/-- The recovery criterion at error one half. -/
@[expose] def half : Prop :=
  Recovery.Criterion

/-- Widths are computable on the public registers even when data follow. -/
@[expose] def evaluable {I : Type} (n m : I → ℕ) (args : I → List ℕ) : Prop :=
  ∀ {X : Type} (i : X → I) (tail : X → List ℕ),
    Program (fun x => n (i x)) (fun x => registers (args (i x) ++ tail x)) (fun x => m (i x)) ∧
    Bounded (fun x => n (i x)) (fun x => m (i x))

/-- The high marker distinguishes all finite words, including all-zero outputs. -/
@[expose] def widths : Prop :=
  (∀ {l : ℕ} (x : Word l),
    Nat.log 2 (2^l + number x) = l ∧ Place.word l (2^l + number x) = x) ∧
  (∀ {I : Type} {n m : I → ℕ} {args : I → List ℕ}
    {req : (i : I) → (Word (n i) × Word (n i) → Word (m i)) → Prop},
    Construct n m args req → evaluable n m args →
    Program n (fun i => registers (args i)) m ∧
    ∃ F : (i : I) → Word (n i) × Word (n i) → Word (m i),
      (∀ i, req i (F i)) ∧
      Program (fun z : Calls n => n z.1)
        (fun z => registers (args z.1 ++ [number z.2.1,number z.2.2]))
        (fun z => 2^(m z.1) + number (F z.1 z.2))) ∧
  (∀ {I : Type} (p : I → Maximum.Goal) (b : Mode),
    (∀ i, (p i).k₁ ≤ (p i).n ∧ (p i).k₂ ≤ (p i).n ∧
      (p i).u ≤ (p i).n ∧ (p i).r ≤ (p i).n) →
    evaluable (fun i => (p i).n) (fun i => (p i).optimalBits b (p i).r)
      (fun i => (p i).data)) ∧
  ∀ b : Mode, evaluable (fun i : Recovery.Feasible b => i.val.n)
    (fun i => i.val.available b + 1 - i.val.u)
    (fun i => [i.val.n,i.val.k₁,i.val.k₂,i.val.u])

/-- At error one quarter the disclosed threshold can decide the last bit. -/
@[expose] def quarter : Prop :=
  ∀ n ρ : ℕ, 3 ≤ n →
    (∃ F : Word n → Word (n-1),
      Highest.secure ⟨n,n-1,n,0,ρ⟩ .sum (1/4) (fun z => F z.1)) ∧
    ∀ (m : ℕ) (F : Word n → Word m),
      Highest.secure ⟨n,n-1,n-1,0,ρ⟩ .sum (1/4) (fun z => F z.1) → m ≤ n-2

end PolylogExtractors.Paper

namespace PolylogExtractors.Verified

/-- Theorem 1.1 (`thm:length`). Pair and sum extractors attain the exact lengths, including the
boundary corrections. -/
theorem length : Paper.length := by sorry

/-- §1 (`sec:results`). A sum program also extracts from uniform affine cosets. -/
theorem affineSource : Paper.affineSource := by sorry

/-- Theorem 1.2 (`thm:error`). The optimized binomial deficit bounds the minimax error and gives its
Poisson limit. -/
theorem profile : Paper.profile := by sorry

/-- §1 (`sec:results`). The loss from using a finite population is small uniformly in the number of
classes. -/
theorem population : Paper.population := by sorry

/-- §1 (`sec:results`). With one observed bit and unit load the optimum splits the mass unequally.
-/
theorem twoClasses : Paper.twoClasses := by sorry

/-- Proposition 10.1 (`prop:levels`). Two means characterize the optimal allocations for both
deficit laws. -/
theorem levels : Paper.levels := by sorry

/-- §10 (`sec:deficit`). Odd conditioning preserves the lower moments but increases the expected
shortfall. -/
theorem parity : Paper.parity := by sorry

/-- §11 (`sec:converse`). Observing the first input alone suffices for the sampling lower bound. -/
theorem lower : Paper.lower := by sorry

/-- §11 (`sec:converse`). In the pair problem the lower bound also holds with the inputs exchanged.
-/
theorem reverse : Paper.reverse := by sorry

/-- Proposition 11.1 (`prop:half`). Beyond the available entropy one extra bit at error one half
requires and permits recovery. -/
theorem half : Paper.half := by sorry

/-- §1. The output width and the zero-padded word can be recovered from one integer. -/
theorem widths : Paper.widths := by sorry

/-- §1. Error one quarter distinguishes full disclosure entropy from a deficit of one bit. -/
theorem quarter : Paper.quarter := by sorry

end PolylogExtractors.Verified
