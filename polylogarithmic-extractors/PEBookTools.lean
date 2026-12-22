module

public import PEBookCore

/-! # Experiments with joint observations and the requirements on the algorithms -/

public section
noncomputable section

open scoped PolylogExtractors.Numerals

section PEFullCells

open Classical

namespace PolylogExtractors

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

end PEFullCells

section PEDual

open Classical

namespace PolylogExtractors

namespace Flat

open Finset

variable {n m t : ℕ}

/-- Pairing a column with the input gives a linear functional. -/
@[expose] def linear (w : Word n) : Module.Dual (ZMod 2) (Word n) where
  toFun x := ∑ i, x i * w i
  map_add' x y := add_dotProduct x y w
  map_smul' r x := smul_dotProduct r x w

/-- Coordinates of the vector representing a functional. -/
@[expose] def coords (f : Module.Dual (ZMod 2) (Word n)) : Word n :=
  fun i => f (Pi.single i 1)

/-- The transpose of a map between binary coordinate spaces. -/
@[expose] def transpose (E : Word m →ₗ[ZMod 2] Word n) : Word n →ₗ[ZMod 2] Word m where
  toFun w := coords ((linear w).comp E)
  map_add' u v := funext fun i => dotProduct_add (E (Pi.single i 1)) u v
  map_smul' r u := funext fun i => dotProduct_smul r (E (Pi.single i 1)) u

end Flat

end PolylogExtractors

end PEDual

section PEApplicationsBranch

open Classical

namespace PolylogExtractors.Cuts

/-- The binary field of query answers and output bits. -/
abbrev F := ZMod 2

/-- Binary vector spaces indexed by input length. -/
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

/-- The root is internal and its future query rank exceeds k. -/
@[expose] def startsAbove (k : ℕ) : Prop :=
  ∃ r, P.root = .inl r ∧ P.above k r

/-- A crossing edge identified by vertex and answer, or `none` at the root. -/
abbrev Entry (s : ℕ) := Option (Fin s × F)

/-- The root takes the empty edge. At a crossing edge we retain both
the tail vertex and the indicated answer, even on parallel edges. -/
@[expose] def enters (k : ℕ) (x : V n) : Entry s → Prop
  | none => ¬ P.startsAbove k
  | some e => P.startsAbove k ∧ P.above k e.1 ∧
      (∀ v, P.branch e.1 e.2 = .inl v → ¬ P.above k v) ∧ P.Traverses e.1 e.2 x

/-- Destination of the crossing edge, or the root for `none`. -/
@[expose] def head : Entry s → Fin s ⊕ F
  | none => P.root
  | some e => P.branch e.1 e.2

/-- Include answers to every query reachable from the head and the final bit. -/
abbrev View (s : ℕ) := Entry s × (Fin s → F) × F

/-- Answers to all queries reachable from v, with zeroes elsewhere. -/
@[expose] def answers (v : Fin s ⊕ F) (x : V n) : Fin s → F :=
  fun u => if ∃ w, v = .inl w ∧ u ∈ P.descendants w then P.query u x else 0

/-- The cut entry, all query answers reachable from its head and the output bit. -/
@[expose] def view (k : ℕ) (x : V n) : View s :=
  let e := Classical.epsilon (P.enters k x)
  (e,P.answers (P.head e) x,P.run x)

end Program

end Branch

end PolylogExtractors.Cuts

end PEApplicationsBranch

section PEUniform

open Classical

namespace PolylogExtractors

open Finset

variable {X : Type} [Fintype X] {k : ℕ} {s : Finset X} {n : ℕ}

/-- Flat law on a specified set. -/
@[expose] def flat (s : Finset X) (x : X) : ℝ :=
  if x ∈ s then 1 / (s.card:ℝ) else 0

end PolylogExtractors

end PEUniform

section PEChangeCurveClaim

open Classical Finset

namespace PolylogExtractors.ChangeCurve

/-- The positive part missing from a Poisson cell of mean z. -/
@[expose] def deficit (θ z : ℝ) := z * (excess θ z - (1-θ))

/-- Probability laws supported on two means. The slack constraint permits a smaller mean. -/
@[expose] def values (θ a : ℝ) : Set ℝ :=
  {r | ∃ w x y : ℝ, 0 ≤ w ∧ w ≤ 1 ∧ 0 ≤ x ∧ 0 ≤ y ∧ w*x+(1-w)*y ≤ a ∧
    r = w*deficit θ x + (1-w)*deficit θ y}

/-- Supremum of the expected shortfall below `θ` times each Poisson mean over mixtures of at most
two means averaging at most `a`. -/
@[expose] def hull (θ a : ℝ) := sSup (values θ a)

/-- Cost of retaining fraction θ, including the normalized deficit at adjusted load Λ/θ^(t+1). -/
@[expose] def cost (t : ℕ) (Λ θ : ℝ) :=
  let μ := Λ / θ^(t+1)
  1-θ + hull θ μ / μ

/-- Infimum of the limiting error cost over retained fractions in (0,1]. -/
@[expose] def limitValue (t : ℕ) (Λ : ℝ) :=
  sInf (cost t Λ '' Set.Ioc 0 1)

/-- Input, observation and output parameters for the limiting error with changed evaluations. -/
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

/-- Nominal support size `2^k` of one source per observation and output tuple. -/
@[expose] def ratio (p : Case) : ℝ :=
  2^p.k / (2^p.obs * (2^p.l)^(p.t+1))

/-- Candidate extractor on a pair or the canonical representation of its sum. -/
abbrev Map (p : Case) := Word p.n × Word p.n → Word p.l

/-- Both disclosures and every admissible level test use one and the same map. -/
@[expose] def protects (p : Case) (mode : Mode) (F : p.Map) (r : ℝ) : Prop :=
  ∀ μ ν, Source μ p.k → Source ν p.k →
    ∀ A : Word p.n → Word p.n → Word p.obs, Observed A p.ρ →
    ∀ f g : Changes p.n p.t, changeError mode μ ν A f g F ≤ r

/-- Infimum of the error attainable uniformly over both disclosures and all allowed changes. -/
@[expose] def optimum (p : Case) (mode : Mode) : ℝ :=
  sInf {r | ∃ F, p.protects mode F r}

/-- Positive input length and report count, with k at most n. -/
@[expose] def Valid (p : Case) : Prop := 0 < p.n ∧ p.k ≤ p.n ∧ 0 < p.t

/-- Dimension, observation and rank contributions to the linear entropy requirement. -/
@[expose] def P (p : Case) := 20 + Nat.clog 2 (4*p.n) + p.obs + p.ρ

/-- Observation rank parameter plus the squared logarithmic dimension scale. -/
@[expose] def Q (p : Case) := p.ρ + (scale p.n)^2

/-- Program parameters in the order `[n, k, t, obs, ρ, l]`. -/
@[expose] def args (p : Case) := [p.n,p.k,p.t,p.obs,p.ρ,p.l]

end Case

end PolylogExtractors.ChangeCurve

end PEChangeCurveClaim

section PECodecStatement

open Classical Finset

namespace PolylogExtractors.SplitState

/-- The printed threshold, after clearing the inverse-rate denominator. -/
@[expose] def Room (A C : ℕ) (p : Params) :=
  1 ≤ p.m ∧ 1 ≤ p.b ∧ p.m+p.ℓ < p.n ∧
    sufficient A p.n (p.n-(p.m+p.ℓ)) 0 (C*(p.b+scale p.n))

/-- A code family uses a single tape-length calculation and single
encoding and decoding algorithms on all its inputs. -/
@[expose] def Family {I : Type} (p : I → Params) (args : I → List ℕ)
    (goal : (i : I) → {t : ℕ} → Encoder (p i).n (p i).m t → Decoder (p i).n (p i).m → Prop) :=
  ∃ (t : I → ℕ) (E : (i : I) → Encoder (p i).n (p i).m (t i))
    (D : (i : I) → Decoder (p i).n (p i).m),
    (∀ i : I, goal i (E i) (D i)) ∧
    Bounded (fun i : I => (p i).n) t ∧
    Program (fun i : I => (p i).n) (fun i => registers (args i)) t ∧
    Program (fun w : (i : I) × Word (p i).m × Word (t i) => (p w.1).n)
      (fun w => registers (args w.1 ++ [number w.2.1, number w.2.2]))
      (fun w => pack (E w.1 w.2.1 w.2.2)) ∧
    Program (fun w : (i : I) × WordPair (p i).n => (p w.1).n)
      (fun w => registers (args w.1 ++ [number w.2.1, number w.2.2]))
      (fun w => answer (D w.1 w.2))

/-- Parameters meeting the slack requirement for a single reported change. -/
abbrev Requests (A C : ℕ) := {p : Params // Room A C p}

/-- The one-report code including the transcript and marker. -/
@[expose] def OneReport (A : ℕ) :=
  (∃ C : ℕ, 1 ≤ C ∧ Family (fun i : Requests A C => i.val) (fun i => i.val.args)
    (fun i => Works i.val)) ∧ Converse

end PolylogExtractors.SplitState

end PECodecStatement

section PEHighestSecure

open Classical Finset

namespace PolylogExtractors.Highest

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

end PEHighestSecure

section PEJointChangesClaim

open Classical Finset

namespace PolylogExtractors.JointChanges

/-- Smaller rank penalty using either the logarithmic scale or `((t+1)n/k)^A`. -/
@[expose] def rate (A : ℕ) (v : ListCase) :=
  min ((v.ρ + scale v.n ^ 2)^2)
    (((v.ρ+1)^2 * ((v.t+1)*v.n)^A + v.k^A - 1) / v.k^A)

/-- Entropy cost before constants, including observation, accuracy, list length and rank. -/
@[expose] def price (A : ℕ) (v : ListCase) :=
  let N := v.t+1
  let R := rate A v
  (scale v.n + v.b + v.obs) * N^6 * Nat.clog 2 (2*N) * R *
    (1 + Nat.clog 2 (2+N*R))

/-- Positive n, k, b and t satisfying C·price ≤ k ≤ n. -/
@[expose] def Valid (A C : ℕ) (v : ListCase) : Prop :=
  1 ≤ v.n ∧ 1 ≤ v.k ∧ v.k ≤ v.n ∧ 1 ≤ v.b ∧ 1 ≤ v.t ∧ C * price A v ≤ v.k

/-- List parameters meeting the construction threshold for constants A and C. -/
abbrev Domain (A C : ℕ) := {v : ListCase // Valid A C v}

/-- For every allowed source pair, observation and list of changes, error is at most `2⁻ᵇ` given
either input, the observation and all reports. -/
@[expose] def secure (v : ListCase) (mode : Mode) {l : ℕ}
    (F : Word v.n × Word v.n → Word l) : Prop :=
  ∀ μ ν, Source μ v.k → Source ν v.k →
    ∀ A : Word v.n → Word v.n → Word v.obs, Observed A v.ρ →
    ∀ f g : Changes v.n v.t, changeError mode μ ν A f g F ≤ v.eps

/-- List parameters, input representation and scale factor for constructing the seed. -/
structure Plan where
  /-- Source, observation, accuracy and list parameters shared by both modes. -/
  v : ListCase
  /-- Whether the extractor sees the two inputs separately or only their sum. -/
  mode : Mode
  /-- Multiplier setting the parsed seed length from B and J. -/
  C₁ : ℕ

namespace Plan

/-- Dimension for the seed map, doubled when it represents a pair. -/
abbrev n (p : Plan) := Disclosure.ambient p.mode p.v.n

/-- Min-entropy required of each source before disclosure. -/
abbrev k (p : Plan) := p.v.k

/-- Exponent b in the target error 2^−b. -/
abbrev b (p : Plan) := p.v.b

/-- Number of separately changed arguments evaluated with the same extractor. -/
abbrev t (p : Plan) := p.v.t

/-- Bits in the joint observation retained when disclosing either input. -/
abbrev obs (p : Plan) := p.v.obs

/-- Rank parameter for the level tests of the joint observation. -/
abbrev ρ (p : Plan) := p.v.ρ

/-- Base output length after sharing the available bits among t+1 evaluations. -/
abbrev m (p : Plan) := p.v.m

/-- Sum of the logarithmic dimension scale, error exponent and observation width. -/
@[expose] def B (p : Plan) := scale p.n + p.b + p.obs

/-- Logarithmic factor determined by the number of B-bit blocks covering m bits. -/
@[expose] def J (p : Plan) := 1 + Nat.clog 2 (2 + (p.m+p.B-1)/p.B)

/-- Parsed seed length in bits, equal to C₁ times B times J. -/
@[expose] def d (p : Plan) := p.C₁ * p.B * p.J

/-- Round the optimum share up to the next integer, saturating at all names.
The subtraction uses that 2^b divides 2^d. -/
@[expose] def keep (p : Plan) : ℕ :=
  2^p.d - (2^(p.d-p.b) - ((2^p.d-2^(p.d-p.b))/p.t + 1))

/-- Number of available seed values, restricted only for the longer output. -/
@[expose] def slots (p : Plan) (extra : Bool) := if extra then p.keep else 2^p.d

/-- The low d bits of the output encode an allowed seed. -/
@[expose] def legal (p : Plan) (extra : Bool) (z : ℕ) :=
  z % 2^p.d < p.slots extra

/-- Each row and column of `(x,y) ↦ F (read p.mode x y)` realizes exactly the words with allowed
seed values. -/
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

end PEJointChangesClaim

section PEJointCellsClaim

open Classical

namespace PolylogExtractors.JointCells

/-- Admissible cell parameters with sufficient entropy and positive moment order divisible by
four. -/
abbrev Domain (A C : ℕ) :=
  {p : CellCase // 1 ≤ p.n ∧ p.k₁ ≤ p.n ∧ p.k₂ ≤ p.n ∧ 4 ≤ p.H ∧ 4 ∣ p.H ∧
    sufficient A p.n p.small p.ρ
      (C * (p.H^6 * Nat.clog 2 (2*p.H) * (scale p.n + p.u + p.r)))}

/-- Joint observation of the two support indices before extraction. -/
abbrev Obs (p : CellCase) := Word p.k₁ → Word p.k₂ → Word p.u

/-- Extractor on ambient inputs with output length adjusted for observations and loss. -/
abbrev Output (p : CellCase) (m : Mode) := Word p.n × Word p.n → Word (p.length m p.r)

/-- Nominal mean count 2^r per cell, averaged over uniform trials. -/
abbrev load (p : CellCase) : ℝ := 2^p.r

/-- Tolerance for discarded trials, discarded shortfall and factorial moment errors. -/
abbrev ε (p : CellCase) : ℝ := 1/2^p.precision

variable {p : CellCase} {m : Mode}

/-- Mean positive shortfall from the target, normalized by the nominal cell load. -/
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

/-- Swap the observation arguments when the support index lengths coincide. -/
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

/-- Uniform construction representing observed extraction errors by cell counts with controlled
factorial moments. -/
@[expose] def Construction (A : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ m : Mode,
    Construct (fun i : Domain A C => i.val.n)
      (fun i => i.val.length m i.val.r)
      (fun i => i.val.args ++ [i.val.r,i.val.H])
      (fun i F => i.val.u+i.val.r ≤ i.val.small ∧ Works i.val m F)

end PolylogExtractors.JointCells

end PEJointCellsClaim

section PEApplicationsMachine

open Classical

namespace PolylogExtractors.Cuts

/-- The 2^s possible internal states of an s-bit machine. -/
abbrev State (s : ℕ) := Fin (2^s)

/-- A transition records the next state and emitted bit. -/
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

/-- Probability that the last `min(t,n)` bits emitted in `t` steps from `v`, padded on the left
with zeros, form `y`. -/
@[expose] def suffix (t : ℕ) (v : State s) (y : V n) :=
  M.walk t v (fun z _ => if z = y then 1 else 0)

/-- Some suffix from v with t steps left has mass at least 2^−h. -/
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

end PEApplicationsMachine

section PEJointCellsFrame

open Classical Finset

namespace PolylogExtractors.JointCells

/-- One index from each of the two source supports. -/
abbrev Point (p : CellCase) := Word p.k₁ × Word p.k₂

/-- Output word indexing a cell at the prescribed length. -/
abbrev Answer (p : CellCase) (m : Mode) := Word (p.length m p.r)

/-- Seed and support data factoring each fixed-seed, fixed-tag output fiber into a rectangle. -/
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

/-- Actual seed obtained by adding the embedded support points and applying G. -/
@[expose] def β (w : Point p) := q.G (q.X w.1 + q.Y w.2)

/-- Pairs matching the trial tag and output under the seed specified by that output. -/
@[expose] def base (z : p.Trial m) : Finset (Point p) :=
  univ.filter fun w => p.tag m w.2 = z.1.1 ∧ q.out (q.index z.2) w = z.2

/-- Pairs in the base fiber also matching the trial observation. -/
@[expose] def deck (A : Obs p) (z : p.Trial m) : Finset (Point p) :=
  (q.base z).filter fun w => A w.1 w.2 = z.1.2

/-- Count of matching pairs whose actual seed agrees with the output seed. -/
@[expose] def hits (A : Obs p) (z : p.Trial m) :=
  ((q.deck A z).filter fun w => q.β w = q.index z.2).card

/-- Upper cutoff 2^(d+u+r+1) for the base fiber size. -/
abbrev U : ℕ := 2 ^ (q.key.d + (p.u+p.r) + 1)

/-- The trial passes the size cutoff before filtering by observation. -/
@[expose] def keep (z : p.Trial m) := (q.base z).card ≤ q.U

/-- Joint seed guarantee and numerical hypotheses needed to control the cell moments. -/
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

end PEJointCellsFrame

section PEApplicationsClaims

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

end PEApplicationsClaims

section PESamplingMode

open Classical

namespace PolylogExtractors

namespace Sampling

open Real Finset

variable {N R s i j : ℕ}

variable {n l : ℕ} {f : ℝ}

/-- Binomial mass. The coefficient vanishes outside the support. -/
@[expose] def bin (n : ℕ) (f : ℝ) (i : ℕ) : ℝ := n.choose i * f^i * (1-f)^(n-i)

end Sampling

end PolylogExtractors

end PESamplingMode

section PEQuestionProtocol

open Classical Finset

namespace PolylogExtractors.Question

variable {n u v : ℕ}

/-- Every observation level set is a Cartesian rectangle, possibly empty. -/
@[expose] def Fibres (A : Word n → Word n → Word u) :=
  ∀ i, ∃ S T : Set (Word n), ∀ x y, A x y = i ↔ x ∈ S ∧ y ∈ T

end PolylogExtractors.Question

end PEQuestionProtocol

section PEDenseFiber

namespace PolylogExtractors.Dense.Weil

open Polynomial Finset

variable {F : Type*} [Field F] [Fintype F] [CharP F 2] {ν j : ℕ} {P W : F[X]}

/-- Binary scale 2^⌊ν/2⌋ in the character sum estimate over 2^ν elements. -/
@[expose] def root (ν : ℕ) : ℕ := 2^(ν/2)

end PolylogExtractors.Dense.Weil

end PEDenseFiber

section PEFiniteProfile

open Classical Finset

namespace PolylogExtractors

/-- Averaged deficit of a binomial random variable below its own mean. -/
@[expose] def binLoss (R : ℕ) (z : ℝ) : ℝ :=
  ∑ i ∈ range (R+1), pos (z-i) * Sampling.bin R (z/R) i

/-- Sum the expected binomial shortfalls at means `zᵢ ∈ [0,R]` for `R` trials and divide by `Jλ`. -/
@[expose] def binObjective {J : ℕ} (R : ℕ) (lam : ℝ) (z : Fin J → ℝ) : ℝ :=
  (∑ i, binLoss R (z i)) / (J*lam)

/-- The finite preimage profile. At a feasible allocation each mean is
at most J times the common average. We use this when J times that
average is at most R. -/
@[expose] def phi (R J : ℕ) (lam : ℝ) : ℝ :=
  sSup {v | ∃ z : Fin J → ℝ, Feasible lam z ∧ v = binObjective R lam z}

end PolylogExtractors

end PEFiniteProfile

section PEPlace

open Classical

namespace PolylogExtractors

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

end PEPlace

section PEFiniteLength

open Classical Finset

namespace PolylogExtractors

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

/-- Output length in the optimality theorem, including corrections for small entropy deficits. -/
@[expose] def optimalBits (p : Context) (mode : Mode) (r : ℕ) : ℕ :=
  if r = 0 then p.length mode r + if p.lack mode ≤ 1 then 1 else 0
  else if p.lack mode = 0 then Disclosure.ambient mode p.n
  else p.length mode r + p.bonus mode r

end Context

end PolylogExtractors

end PEFiniteLength

section PEHarvestParity

namespace PolylogExtractors.Harvest.Parity

open Classical Finset

variable {H i : ℕ}

/-- Probability of i heads among 2H independent fair coin tosses. -/
@[expose] def original (H i : ℕ) : ℝ := ((2*H).choose i : ℝ) / 2^(2*H)

/-- For positive H, the binomial law conditioned on an odd count. -/
@[expose] def oddLaw (H i : ℕ) : ℝ := if Odd i then 2*original H i else 0

end PolylogExtractors.Harvest.Parity

end PEHarvestParity

section PEWindow

open Classical

namespace PolylogExtractors

variable {X Y Z : Type} {n f g h r : X → ℕ} {m : Y → ℕ}
  {v : X → ℕ → ℕ} {w : Y → ℕ → ℕ} {π : Y → X}

/-- Zero beyond the end of a word. -/
@[expose] def digit {n : ℕ} (x : Word n) (i : ℕ) : ZMod 2 :=
  if hi : i < n then x ⟨i,hi⟩ else 0

/-- d consecutive bits starting at position b. -/
@[expose] def window {n : ℕ} (d b : ℕ) (x : Word n) : Word d :=
  fun i => digit x (b+i.val)

end PolylogExtractors

end PEWindow

section PEDenseTerm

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

/-- The original denominator is nonzero at x. -/
@[expose] def Regular (a : Term F) (x : F) := eval x a.den ≠ 0

/-- Quotient of polynomial evaluations, with value zero when the denominator vanishes. -/
@[expose] def val (a : Term F) (x : F) := eval x a.num / eval x a.den

/-- Both numerator and denominator have degree at most d before cancellation. -/
@[expose] def Deg (a : Term F) (d : ℕ) := a.num.natDegree ≤ d ∧ a.den.natDegree ≤ d

end Term

end PolylogExtractors.Dense.RatTest

end PEDenseTerm

section PESharpLength

open Classical Finset

namespace PolylogExtractors.Maximum

/-- r=2b−2. -/
structure Goal extends Context where
  /-- Output loss parameter equal to twice the error exponent minus two. -/
  r : ℕ

/-- Context arguments followed by the loss parameter r. -/
@[expose] def Goal.data (p : Goal) := p.args ++ [p.r]

/-- Feasible dimensions satisfying either the general or the small-deficit entropy bound. -/
@[expose] def Goal.standard (p : Goal) (A C : ℕ) (m : Mode) : Prop :=
  1 ≤ p.n ∧ p.k₁ ≤ p.n ∧ p.k₂ ≤ p.n ∧
    (sufficient A p.n p.small p.ρ (C*(scale p.n+p.u+p.r)) ∨
      C * ((p.ρ+1)^2*(scale p.n + p.lack m + p.r)) ≤ p.small)

/-- Length goals meeting the entropy threshold for the specified mode. -/
abbrev Cases (A C : ℕ) (m : Mode) := {p : Goal // p.standard A C m}

/-- The extractor achieves error at most 2^(−(r+2)/2) under the required disclosures. -/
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

end PESharpLength

section PEJointChangesPlan

open Classical Finset

namespace PolylogExtractors.JointChanges.Plan

/-- Common entropy bound after subtracting the joint observation width. -/
abbrev effective (p : Plan) := p.v.effective

/-- Additional condition for the longer construction on admissible parameters. -/
abbrev second (p : Plan) := p.v.second

/-- Internal error exponent for hashing and trimming, equal to 100B. -/
@[expose] def u (p : Plan) := 100*p.B

/-- Internal tolerance 2^−u for discarding negligible contributions. -/
@[expose] def δ (p : Plan) : ℝ := 1 / 2^p.u

/-- Raw seed width, twice the number of parsed seed bits. -/
@[expose] def e (p : Plan) := p.d+p.d

/-- Seed error exponent 16(t+1)e for raw seeds of width e. -/
@[expose] def a₀ (p : Plan) := 16*(p.t+1)*p.e

/-- Seed parameters for entropy ⌊m/4⌋ and up to 2t+1 separate changes. -/
@[expose] def need (p : Plan) : Seed :=
  ⟨p.n,p.m/4,p.a₀,p.e,2*p.t+1,p.ρ⟩

/-- The base length exhausts the effective entropy and accuracy allowance without rounding. -/
@[expose] def exactLength (p : Plan) : Prop :=
  (p.t+1)*p.m+2*p.b = p.effective+2

/-- Clear the least significant bit of a parsed seed. -/
@[expose] def reset {d : ℕ} (s : Word d) : Word d :=
  ListCase.unpack d (number s - number s % 2)

/-- Reduce modulo `keep` for extra length, otherwise apply the conditional exact-length reset. -/
@[expose] def parse (p : Plan) (extra : Bool) (z : Word p.e) : Word p.d :=
  if extra then ListCase.unpack p.d (number z % p.keep)
  else
    let s := ListCase.unpack p.d (number z)
    if p.exactLength ∧ number z / 2^p.d % 2^(10*p.B) = 0 then reset s else s

/-- Dimension, accuracy and seed width inequalities required for the two output lengths. -/
structure Setup (p : Plan) : Prop where
  dim : 1 ≤ p.v.n
  cap : p.k ≤ p.v.n
  changes : 1 ≤ p.t
  accuracy : 1 ≤ p.b
  many : p.t+1 ≤ p.n
  width : 12*p.u ≤ p.d
  room : 1000*p.a₀ ≤ p.m

end PolylogExtractors.JointChanges.Plan

end PEJointChangesPlan

section PEDirectionHalf

open Module

namespace PolylogExtractors.Directions

variable {n d w : ℕ}

/-- Binary linear maps from n input bits to w output bits. -/
abbrev Lin (n w : ℕ) := Word n →ₗ[ZMod 2] Word w

end PolylogExtractors.Directions

end PEDirectionHalf

section PEJointCellsFresh

open Classical Finset

namespace PolylogExtractors.JointCells

/-- Tolerance 2^(−20L) for the independent seed comparison at precision exponent L. -/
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

end PEJointCellsFresh

section PEQuestionRead

open Classical Finset

namespace PolylogExtractors.Question

variable {n u v : ℕ}

/-- Shallow trees defining observation levels by conjunction give probabilistic rank bounds after
relabeling. -/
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

end PEQuestionRead

section PEHarvestClaims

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

/-- Admissible prediction goals with one observation bit and error at most one quarter. -/
abbrev PredictionCases (A C : ℕ) (mode : Mode) :=
  {p : Goal // p.standard A C mode ∧ p.u = 1 ∧ 2 ≤ p.r}

/-- The rank and entropy costs include both global and near-uniform options. -/
@[expose] def Predictions (A : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ mode : Mode,
    Construct (fun i : PredictionCases A C mode => i.val.n)
      (fun i => i.val.length mode i.val.r) (fun i => i.val.data)
      (fun i F => withError i.val mode F ∧ Predicates i.val mode F)

namespace Scale

/-- Entropy and size requirements for continuation without observations. -/
abbrev Admit (A C : ℕ) (p : Accuracy) :=
  1 ≤ p.n ∧ 1 ≤ p.b ∧ p.u = 0 ∧ p.ρ = 0 ∧ p.k₁+p.k₂ ≤ p.n ∧
    sufficient A p.n p.small 0 (C * (scale p.n + p.b))

end Scale

/-- Parameters meeting the continuation entropy bounds without an auxiliary observation. -/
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

end PEHarvestClaims

section PEHarvestIncrease

namespace PolylogExtractors.Harvest.Parity

open Classical Finset

variable {H : ℕ}

/-- For positive H, expected shortfall below H conditional on an odd count. -/
abbrev conditionedLoss (H : ℕ) :=
  ∑ i ∈ range (2*H+1), pos ((H:ℝ)-i)*oddLaw H i

end PolylogExtractors.Harvest.Parity

end PEHarvestIncrease

section PEDenseView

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

end PEDenseView

section PEJointChangesModel

open Classical Finset

namespace PolylogExtractors.JointChanges

/-- Parsed seed words indexing the hash family. -/
abbrev Plan.Code (p : Plan) := Word p.d

end PolylogExtractors.JointChanges

end PEJointChangesModel

section PEExpandedModel

open Classical Finset

namespace PolylogExtractors.Expanded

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

/-- Seeded hash producing the output bits beyond the parsed seed. -/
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

/-- Require sufficient point weight and at most twice uniform mass in the target bucket. -/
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

/-- Plan bounds, valid extra length, injective support lists and a strong linear hash. -/
structure Basic (q : Experiment) : Prop where
  scale : q.p.Setup
  more : q.extra = true → q.p.second
  injX : Function.Injective q.X
  injY : Function.Injective q.Y
  reader : Strong q.H (q.p.m-3*q.p.u) q.p.u

end Experiment

end PolylogExtractors.Expanded

end PEExpandedModel
