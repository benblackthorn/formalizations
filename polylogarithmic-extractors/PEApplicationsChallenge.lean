module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Observations, prediction and continuation

A transcript records a path through binary tests. Only its level sets are charged to the
observation budget. A prediction counts as one bit. The continuation statements specify exactly
which data are retained after a cut of a source or a branching program.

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

/-- Parameters of the exact-length theorem. -/
structure Accuracy extends Context where
  /-- Desired exponent. -/
  b : ℕ

namespace Disclosure

/-- Dimension passed to the sum construction. -/
@[expose] def ambient (b : Mode) (n : ℕ) := bif b then n else n+n

end Disclosure

/-- Uniform mass on binary words. -/
@[expose] def fair (n : ℕ) : Word n → ℝ := fun _ => 1 / (2 : ℝ)^n

/-- Uniform average, including all cells of zero count. -/
@[expose] def avg {X : Type} [Fintype X] (f : X → ℝ) : ℝ :=
  (∑ x, f x) / (Fintype.card X : ℝ)

/-- Depth counts disjunctions, with negation free. The leaves take the original arguments. -/
inductive ObservationTree {n : ℕ} (S : ℕ) : ℕ → (Word n → Word n → Prop) → Prop where
  | rect {d : ℕ} (U V : Word n → Prop) : ObservationTree S d (fun x y => U x ∧ V y)
  | eq {d : ℕ} {α : Type} (u v : Word n → α) : ObservationTree S d (fun x y => u x = v y)
  | cmp {d : ℕ} (u v : Word n → ℝ) : ObservationTree S d (fun x y => u x ≥ v y)
  | affine {d : ℕ} (H : Submodule (ZMod 2) (Word n × Word n)) (p : Word n × Word n) :
      ObservationTree S d (fun x y => (x,y)-p ∈ H)
  | neg {d : ℕ} {F : Word n → Word n → Prop} (a : ObservationTree S d F) :
      ObservationTree S d (fun x y => ¬ F x y)
  | join {r d : ℕ} (F : Fin r → Word n → Word n → Prop) (width : r ≤ S)
      (a : ∀ i, ObservationTree S d (F i)) : ObservationTree S (d+1) (fun x y => ∃ i, F i x y)

/-- A uniform output makes the predicate true with probability one half. -/
@[expose] def BalancedPredicate {m : ℕ} (B : Word m → Prop) : Prop :=
  avg (fun z => if B z then (1 : ℝ) else 0) = 1/2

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

/-- The two alternatives defining the rate cost of Section 1.
The denominator in the second alternative has been cleared. -/
@[expose] def sufficient (A₀ n k ρ cost : ℕ) : Prop :=
  1 ≤ k ∧ (cost * (ρ + scale n ^ 2)^2 ≤ k ∨
    cost * (ρ + 1)^2 * n^A₀ ≤ k * k^A₀)

end PolylogExtractors

namespace PolylogExtractors.Cuts
open Classical

/-- The binary field for linear queries. -/
abbrev F := ZMod 2

/-- The space of possible input words. -/
abbrev V := Word

/-- The advantage of a test with the specified view over its value on
independent uniform output, evaluated before averaging over the input. -/
@[expose] def gain {m : ℕ} {Y : Type} (T : Y → Word m → ℝ) (y : Y) (w : Word m) :=
  T y w - avg (T y)

namespace Branch

/-- A deterministic linear branching program on `n` bits with `s` internal vertices.
The internal vertices have a topological order. The root and each branch can be
an internal vertex or a sink labeled by its output bit. Size includes unreachable
internal vertices. A sink alone gives a constant program of size zero. -/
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

/-- The output from a given vertex. Strict increase of the internal indices forces
a sink within `s` steps, so the internal case of `Sum.elim` is unreachable. -/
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

/-- The syntactic strong read-once conditions of Chattopadhyay and Liao.
Across an edge the two spans are disjoint. At a reachable internal vertex they
share exactly the span of its query. A sink has no future queries. -/
@[expose] def IsStrong : Prop :=
  (∀ u v, P.Edge u v → Disjoint (P.past u) (P.future v)) ∧
  ∀ v, P.Reachable v → P.past v ⊓ P.future v = Submodule.span F {P.query v}

/-- Input `x` takes the branch labeled `a` at `u`. The two labels distinguish
branches even when both lead to the same vertex. -/
@[expose] def Traverses (u : Fin s) (a : F) (x : V n) : Prop :=
  (∃ i : ℕ, (P.step x)^[i] P.root = .inl u) ∧ P.query u x = a

/-- Before the cut the remaining queries over all continuations
have joint rank greater than the specified threshold. -/
@[expose] def above (k : ℕ) (v : Fin s) : Prop :=
  k < Module.finrank F (P.future v)

/-- The root is internal and its future queries exceed the rank cutoff. -/
@[expose] def startsAbove (k : ℕ) : Prop :=
  ∃ r, P.root = .inl r ∧ P.above k r

/-- The root marker or the edge specified by a vertex and its binary answer. -/
abbrev Entry (s : ℕ) := Option (Fin s × F)

/-- The root takes the empty edge. At a crossing edge we retain both
the tail vertex and the indicated answer, even on parallel edges. -/
@[expose] def enters (k : ℕ) (x : V n) : Entry s → Prop
  | none => ¬ P.startsAbove k
  | some e => P.startsAbove k ∧ P.above k e.1 ∧
      (∀ v, P.branch e.1 e.2 = .inl v → ¬ P.above k v) ∧ P.Traverses e.1 e.2 x

/-- The vertex reached by the specified edge or the root for an initial cut. -/
@[expose] def head : Entry s → Fin s ⊕ F
  | none => P.root
  | some e => P.branch e.1 e.2

/-- Include answers to every query reachable from the head and the final bit. -/
abbrev View (s : ℕ) := Entry s × (Fin s → F) × F

/-- Answers at all descendants of an internal vertex, with zeros elsewhere. -/
@[expose] def answers (v : Fin s ⊕ F) (x : V n) : Fin s → F :=
  fun u => if ∃ w, v = .inl w ∧ u ∈ P.descendants w then P.query u x else 0

/-- The crossing edge, the remaining answers and the computed bit. -/
@[expose] def view (k : ℕ) (x : V n) : View s :=
  let e := Classical.epsilon (P.enters k x)
  (e,P.answers (P.head e) x,P.run x)

end Program

end Branch

end PolylogExtractors.Cuts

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

namespace PolylogExtractors.Cuts
open Classical

/-- The possible memory states with the given bit budget. -/
abbrev State (s : ℕ) := Fin (2^s)

/-- A successor state and the output bit of the transition. -/
abbrev Move (s : ℕ) := State s × F

/-- A time-dependent random transition emits one bit. The step with index
t has t further steps after it. Only indices below n are read. -/
structure Machine (n s : ℕ) where
  /-- Initial machine state before any bits are emitted. -/
  root : State s
  /-- Transition probabilities indexed by subsequent step count, current state and move. -/
  prob : ℕ → State s → Move s → ℝ
  nn : ∀ t v a, 0 ≤ prob t v a
  norm : ∀ t v, (∑ a, prob t v a) = 1

namespace Machine
variable {n s : ℕ} (M : Machine n s)

/-- The current output bit, padded by zeroes. -/
@[expose] def emit (t : ℕ) (a : F) : V n :=
  fun j => if j.val + (t+1) = n then a else 0

/-- Expectation over the emitted word and labelled continuation.
The word is zero before the current vertex. -/
@[expose] def walk : ℕ → State s → (V n → List (Move s) → ℝ) → ℝ
  | 0, _, T => T 0 []
  | t+1, v, T => ∑ a, M.prob t v a * walk t a.1
      (fun z p => T (emit t a.2 + z) (a :: p))

/-- Probability of a particular remaining word from a given state. -/
@[expose] def suffix (t : ℕ) (v : State s) (y : V n) :=
  M.walk t v (fun z _ => if z = y then 1 else 0)

/-- Some remaining word has probability at least two to the minus h. -/
@[expose] def stop (h t : ℕ) (v : State s) : Prop :=
  ∃ y, 1/(2:ℝ)^h ≤ M.suffix t v y

/-- Steps remaining, current state, and the rest of the labelled path. -/
abbrev View (s : ℕ) := ℕ × State s × List (Move s)

/-- Expectation of a test of the view and the complete word. -/
@[expose] def stopped (h : ℕ) (T : View s → V n → ℝ) : ℕ → State s → V n → ℝ
  | 0, v, x => T (0,v,[]) x
  | t+1, v, x =>
    if M.stop h (t+1) v then M.walk (t+1) v (fun z p => T (t+1,v,p) (x+z))
    else ∑ a, M.prob t v a * stopped h T t a.1 (x + emit t a.2)

end Machine

end PolylogExtractors.Cuts

namespace PolylogExtractors.Cuts
variable {n m : ℕ}

/-- Variation tested against all functions in the unit interval. -/
@[expose] def BoundedTest {Y : Type} (T : Y → Word m → ℝ) : Prop :=
  ∀ y z, 0 ≤ T y z ∧ T y z ≤ 1

/-- The output may be tested in the presence of the entire labelled
continuation, beginning at the first vertex with a heavy suffix. -/
@[expose] def Generator (k₁ k₂ b : ℕ) (f : V n → Word m) : Prop :=
  ∀ s : ℕ, ∀ M : Machine n s,
    let d := s + Nat.clog 2 n + b + 3
    Source (M.suffix n M.root) (k₁+k₂+2*d-1) →
    ∀ T : Machine.View s → Word m → ℝ, BoundedTest T →
      M.stopped (k₂+d) (fun y x => gain T y (f x)) n M.root 0 ≤ 1/(2:ℝ)^(b+1)

/-- The view contains all answers below the cut. The second comparison
writes the balanced-predicate correlation separately. -/
@[expose] def Predictor (k₁ k₂ b : ℕ) (f : V n → Word m) : Prop :=
  ∀ s : ℕ, ∀ P : Branch.Program n s, P.IsStrong → s * 2^(k₁+k₂+b+3) ≤ 2^n →
    (∀ T : Branch.Program.View s → Word m → ℝ, BoundedTest T →
      (∑ x, fair n x * gain T (P.view k₂ x) (f x)) ≤ 1/(2:ℝ)^(b+1)) ∧
    ∀ B : Word m → Prop, BalancedPredicate B →
      |∑ x, fair n x * sign (P.run x = 1) * sign (B (f x))| ≤ 1/(2:ℝ)^b

end PolylogExtractors.Cuts

namespace PolylogExtractors.Question
open Classical Finset
variable {n u v : ℕ}

/-- Each value of the transcript has a rectangular inverse image. -/
@[expose] def Fibres (A : Word n → Word n → Word u) :=
  ∀ i, ∃ S T : Set (Word n), ∀ x y, A x y = i ↔ x ∈ S ∧ y ∈ T

end PolylogExtractors.Question

namespace PolylogExtractors
open Classical Finset

namespace Context

/-- The deficit after disclosing the observation, in bits. -/
@[expose] def lack (p : Context) (mode : Mode) :=
  Disclosure.ambient mode p.n - p.available mode + p.u

end Context

end PolylogExtractors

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

end PolylogExtractors.Maximum

namespace PolylogExtractors.Question
open Classical Finset
variable {n u v : ℕ}

/-- Rank budget for arbitrary recodings of adaptive circuit answers. -/
@[expose] def Circuits : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ K : ℕ, 1 ≤ K ∧
    ∀ n u L : ℕ, 1 ≤ L →
    ∀ a : Word u → Fin u → Word n → Word n → Prop,
    ∀ A : Word n → Word n → Word u,
    (∀ i j, ObservationTree (2^L) d (a i j)) →
    (∀ i x y, A x y = i ↔ ∀ j, a i j x y) →
    ∀ B : Word u → Word u,
      Observed (fun x y => B (A x y)) (K * L^(2*d-1) * (L+Nat.clog 2 (n+1)))

end PolylogExtractors.Question

namespace PolylogExtractors.Harvest
open Classical Finset Maximum

/-- For each balanced predicate, all predictions on product sources and all
submatrices are tested against a single map. -/
@[expose] def Predicates (p : Goal) (mode : Mode) {m : ℕ}
    (F : Word p.n × Word p.n → Word m) : Prop :=
  1 ≤ m ∧ ∀ B : Word m → Prop, BalancedPredicate B →
    let target := fun x y => B (F (read mode x y))
    (∀ (μ ν : Word p.n → ℝ), Source μ p.k₁ → Source ν p.k₂ →
      ∀ G : Word p.n → Word p.n → Prop, Low (fun x y => sign (G x y)) p.ρ →
      ∀ ε : ℝ, 0 ≤ ε → (2:ℝ)^(p.r+2)*ε^2 = 1 →
        |(∑ x, ∑ y, μ x * ν y * (if G x y ↔ target x y then 1 else 0)) - 1/2| ≤ ε) ∧
    ∀ (X : Word p.k₁ ↪ Word p.n) (Y : Word p.k₂ ↪ Word p.n),
      ¬ Low (fun i j => sign (target (X i) (Y j))) p.ρ

/-- Parameter choices for a single prediction at error at most one quarter. -/
abbrev PredictionCases (A C : ℕ) (mode : Mode) :=
  {p : Goal // p.standard A C mode ∧ p.u = 1 ∧ 2 ≤ p.r}

/-- The rank and entropy costs include both global and near-uniform options. -/
@[expose] def Predictions (A : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ mode : Mode,
    Construct (fun i : PredictionCases A C mode => i.val.n)
      (fun i => i.val.length mode i.val.r) (fun i => i.val.data)
      (fun i F => withError i.val mode F ∧ Predicates i.val mode F)

namespace Scale

/-- Entropy and size requirements for the continuation estimate. -/
abbrev Admit (A C : ℕ) (p : Accuracy) :=
  1 ≤ p.n ∧ 1 ≤ p.b ∧ p.u = 0 ∧ p.ρ = 0 ∧ p.k₁+p.k₂ ≤ p.n ∧
    sufficient A p.n p.small 0 (C * (scale p.n + p.b))

end Scale

/-- Parameters of the two continuation bounds with no joint observation. -/
abbrev ViewCases (A C : ℕ) := {p : Accuracy // Scale.Admit A C p}

/-- The same explicit map works for both views. The program has no access to
the machine, its size, or any of the answers seen at the cut. -/
@[expose] def Views (A : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ (∀ i : ViewCases A C, 2*i.val.b+3 ≤ i.val.k₁) ∧
    Construct (fun i : ViewCases A C => i.val.n)
      (fun i => i.val.k₁ - (2*i.val.b+2)) (fun i => i.val.args ++ [i.val.b])
      (fun i g =>
        let f := fun x => g (x,0)
        Cuts.Generator i.val.k₁ i.val.k₂ i.val.b f ∧ Cuts.Predictor i.val.k₁ i.val.k₂ i.val.b f)

end PolylogExtractors.Harvest

namespace PolylogExtractors.Harvest.Scale
open Classical Finset Maximum
variable {n d : ℕ}

/-- Ceiling of the squared binary logarithm of twice the input length. -/
@[expose] def bits (n : ℕ) : ℕ := ⌈(Real.logb 2 (↑(2*n:ℕ)))^2⌉₊

end PolylogExtractors.Harvest.Scale

namespace PolylogExtractors.Harvest.Scale
open Classical Finset Maximum
variable {A C n k l s U : ℕ}

/-- Source parameters for a continuation estimate with no observation. -/
abbrev view (n k l b : ℕ) : Accuracy := ⟨⟨n,k,l,0,0⟩,b⟩

/-- Smaller source entropy in the logarithmic specialization. -/
abbrev cost (C n : ℕ) := 2*C*scale n^6

end PolylogExtractors.Harvest.Scale

namespace PolylogExtractors.Harvest.Scale
open Classical Finset Maximum
variable {A C n d a K : ℕ}

/-- Exponent in the logarithmic rank bound for depth d and size exponent a. -/
abbrev degree (d a : ℕ) := a*(2*d-1)+a+2

/-- Logarithmic rank allowance for the circuit family. -/
abbrev rank (d a K n : ℕ) := 2*K*scale n ^ degree d a

/-- Constant factor in the sufficient entropy bound. -/
abbrev price (C K : ℕ) := 4*C*(2*K+1)^2

/-- Exponent of the logarithmic entropy bound for this circuit family. -/
abbrev power (d a : ℕ) := 2+degree d a*2

/-- Parameters for one prediction at the prescribed precision. -/
abbrev task (d a K n x y : ℕ) : Goal := ⟨⟨n,x,y,1,rank d a K n⟩,2*bits n-2⟩

end PolylogExtractors.Harvest.Scale

namespace PolylogExtractors.Harvest.Scale
open Classical Finset Maximum
variable {A C n k l s K : ℕ}

/-- Entropy reserved at each end of the sequential cut. -/
abbrev delay (n s b : ℕ) := s+Nat.clog 2 n+b+3

end PolylogExtractors.Harvest.Scale

namespace PolylogExtractors.Harvest.Scale
open Classical Finset Maximum

/-- Input dimensions and entropy bounds in the circuit specialization. -/
structure Instance (d a K C : ℕ) where
  /-- Common bit length of the two source words. -/
  n : ℕ
  /-- Min-entropy required of the first source. -/
  x : ℕ
  /-- Min-entropy required of the second source. -/
  y : ℕ
  hn : 2 ≤ n
  hx : x ≤ n
  hy : y ≤ n
  fit : price C K * scale n ^ power d a ≤ min x y
variable {d a K C A : ℕ}

/-- The associated single-prediction problem. -/
abbrev Instance.goal (i : Instance d a K C) := task d a K i.n i.x i.y

/-- Agreement with any admissible circuit is close to one half. -/
@[expose] def CircuitBound (d a : ℕ) (p : Goal) (m : Mode) {l : ℕ}
    (F : Word p.n × Word p.n → Word l) :=
  ∀ B : Word l → Prop, BalancedPredicate B →
    ∀ μ ν : Word p.n → ℝ, Source μ p.k₁ → Source ν p.k₂ →
      ∀ L : ℕ, 1 ≤ L → L ≤ scale p.n ^ a →
        ∀ G : Word p.n → Word p.n → Prop, ObservationTree (2^L) d G →
        |(∑ x, ∑ y, μ x * ν y * (if G x y ↔ B (F (read m x y)) then 1 else 0)) - 1/2| ≤
          1/(2:ℝ)^bits p.n

end PolylogExtractors.Harvest.Scale

namespace PolylogExtractors.Paper
open Classical Finset

/-- Observation levels at the default error. -/
@[expose] def observed : Prop :=
  ∀ {n u v : ℕ} {A : Word n → Word n → Word u} (_ : Allowed A v),
    Observed A (32*(v+1))

/-- Every event of a path of adaptively chosen questions. -/
@[expose] def adaptive : Prop :=
  ∀ {n u v : ℕ} (a : Word u → Fin u → Word n → Word n → Prop) (A : Word n → Word n → Word u)
    (_ : ∀ i j, Low (fun x y => sign (a i j x y)) v)
    (_ : ∀ i x y, A x y = i ↔ ∀ j, a i j x y) (B : Word u → Word u),
    Observed (fun x y => B (A x y)) (332*(v+1))

open Question in
/-- Arbitrary recodings of transcripts with rectangular fibers. -/
@[expose] def protocol : Prop :=
  ∀ {n u : ℕ} {A : Word n → Word n → Word u} (_ : Fibres A) (B : Word u → Word u),
    Observed (fun x y => B (A x y)) 0

open Question in
/-- Ordinary complex rank of any transcript event. -/
@[expose] def eventRank : Prop :=
  ∀ {n u : ℕ} {A : Word n → Word n → Word u} (_ : Fibres A) (P : Word u → Prop),
    (Matrix.of fun x y => (sign (P (A x y)) : ℂ)).rank ≤ 2^u

/-- Testing membership in a joint affine subspace. -/
@[expose] def affineTest : Prop :=
  ∀ {n : ℕ} (H : Submodule (ZMod 2) (Word n × Word n)) (p : Word n × Word n),
    EntryRank (fun x y => sign ((x,y)-p ∈ H)) 4 (1/4)

/-- Rank bound for computations on rectangles and comparisons. -/
@[expose] def circuitRank : Prop :=
  Question.Circuits

/-- One map resists prediction. A common sum map gives the two continuation bounds. -/
@[expose] def prediction : Prop :=
  ∃ A, 1 ≤ A ∧ Maximum.Ordinary A ∧ Harvest.Predictions A ∧ Harvest.Views A

open Maximum Harvest Harvest.Scale in
/-- Prediction by bounded-depth circuits with small descriptions. -/
@[expose] def hierarchy : Prop :=
  ∀ d a : ℕ, 1 ≤ d → 1 ≤ a →
    ∃ K C n₀ : ℕ, 1 ≤ K ∧ 1 ≤ C ∧
      (∀ n : ℕ, n₀ ≤ n → price C K * scale n ^ power d a ≤ n) ∧
      ∀ m : Mode,
        Construct (fun i : Instance d a K C => i.n)
          (fun i => i.goal.length m i.goal.r) (fun i => i.goal.data)
          (fun i F => withError i.goal m F ∧ Predicates i.goal m F ∧ CircuitBound d a i.goal m F)

/-- Both small-space sources and strongly read-once linear branching programs. -/
@[expose] def cut : Prop :=
  ∃ A, 1 ≤ A ∧ Harvest.Views A

open Harvest.Scale in
/-- Near-full length for the sequential source. -/
@[expose] def space : Prop :=
  cut ∧ ∀ {C n s K : ℕ} (A : ℕ) (_ : 1 ≤ C) (_ : 2 ≤ n) (_ : K ≤ n)
    (_ : cost C n ≤ K+1-2*delay n s (bits n)-cost C n),
    let k := K+1-2*delay n s (bits n)-cost C n
    Admit A C (view n k (cost C n) (bits n)) ∧
    k + cost C n + 2*delay n s (bits n) - 1 = K ∧
    K ≤ (k-(2*bits n+2)) + 2*s + (2*C+13)*scale n ^ 6

open Harvest.Scale in
/-- Size range against strongly read-once linear branching programs. -/
@[expose] def programs : Prop :=
  cut ∧ ∀ {C : ℕ} (A : ℕ) (_ : 1 ≤ C),
    ∃ n₀, ∀ n : ℕ, n₀ ≤ n →
      Admit A C (view n (cost C n) (cost C n) (bits n)) ∧
        (2:ℕ)^(n-2*cost C n-bits n-3) * 2^(cost C n+cost C n+bits n+3) ≤ 2^n

open Harvest.Scale in
/-- Constant-rate specialization with exponentially small error. -/
@[expose] def rate : Prop :=
  cut ∧ ∀ (A : ℕ) {C U : ℕ} (_ : 1 ≤ C) (_ : 1 ≤ U),
    ∃ q v n₀ : ℕ, 1 ≤ q ∧ 1 ≤ v ∧ ∀ n s K : ℕ, n₀ ≤ n → n ≤ U*(K-2*s) →
      let k := n/q
      let b := n/v
      Admit A C (view n k k b) ∧
        k+k+2*delay n s b-1 ≤ K ∧ b ≤ k-(2*b+2)

open Harvest.Scale in
/-- Error smaller than each prescribed inverse power. -/
@[expose] def negligible : Prop :=
  ∀ {n : ℕ} (d : ℕ) (_ : 2^d ≤ n),
    1/(2:ℝ)^bits n ≤ 1/(n:ℝ)^d

/-- Widths are computable on the public registers even when data follow. -/
@[expose] def evaluable {I : Type} (n m : I → ℕ) (args : I → List ℕ) : Prop :=
  ∀ {X : Type} (i : X → I) (tail : X → List ℕ),
    Program (fun x => n (i x)) (fun x => registers (args (i x) ++ tail x)) (fun x => m (i x)) ∧
    Bounded (fun x => n (i x)) (fun x => m (i x))

/-- The cut map has a public width even before reading the two inputs. -/
@[expose] def cutWidths : Prop :=
  ∀ {A C : ℕ}, (∀ i : Harvest.ViewCases A C, 2*i.val.b+3 ≤ i.val.k₁) →
    evaluable (fun i : Harvest.ViewCases A C => i.val.n)
      (fun i => i.val.k₁ - (2*i.val.b+2)) (fun i => i.val.args ++ [i.val.b])

end PolylogExtractors.Paper

namespace PolylogExtractors.Verified

/-- §1 (`sec:results`). Rank at error one third suffices to control each observation level at high
accuracy. -/
theorem observed : Paper.observed := by sorry

/-- §1 (`sec:results`). Arbitrary recodings of adaptive answers obey the level bound. -/
theorem adaptive : Paper.adaptive := by sorry

/-- §1 (`sec:results`). Rectangular transcript fibers suffice even after arbitrary recoding. -/
theorem protocol : Paper.protocol := by sorry

/-- §1 (`sec:results`). The ordinary complex rank of a transcript event is at most the number of
paths. -/
theorem eventRank : Paper.eventRank := by sorry

/-- §1 (`sec:results`). Membership in an affine subspace admits rank four at error one quarter. -/
theorem affineTest : Paper.affineTest := by sorry

/-- §1 (`sec:results`). Bounded-depth questions give the stated rank bound for every transcript
recoding. -/
theorem circuitRank : Paper.circuitRank := by sorry

/-- Corollary 1.4 (`cor:prediction`). Balanced output predicates resist prediction on all admissible
product sources. -/
theorem prediction : Paper.prediction := by sorry

/-- After Corollary 1.4 (`cor:prediction`). A logarithmic power of entropy gives negligible
advantage for each fixed circuit family. -/
theorem hierarchy : Paper.hierarchy := by sorry

/-- Corollary 1.5 (`cor:cut`). A uniform extractor protects the continuation of a source or a
branching program. -/
theorem cut : Paper.cut := by sorry

/-- After Corollary 1.5 (`cor:cut`). Subtracting twice the space and a logarithmic power leaves the
stated output length. -/
theorem space : Paper.space := by sorry

/-- After Corollary 1.5 (`cor:cut`). The specialized entropy bounds allow the stated range of
branching program sizes. -/
theorem programs : Paper.programs := by sorry

/-- After Corollary 1.5 (`cor:cut`). Positive surplus rate permits linear output at exponentially
small error. -/
theorem rate : Paper.rate := by sorry

/-- After Corollary 1.5 (`cor:cut`). Squared logarithmic precision eventually beats every fixed
inverse power. -/
theorem negligible : Paper.negligible := by sorry

/-- §1. The continuation map has public width k₁−2b−2. -/
theorem cutWidths : Paper.cutWidths := by sorry

end PolylogExtractors.Verified
