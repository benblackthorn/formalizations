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

/-! # Split states, communication and changed reports

The observer sees a transcript and reports on separately changed states. Feedback permits
dependence on previous reports. The copying convention at zero communication has a separate
simulator. The batch existence proof has no time bound. The capacity statement also
includes explicit codes and the converse for arbitrary encoders.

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

end PolylogExtractors

namespace PolylogExtractors
open Classical

/-- Separate changes, with neither linearity nor injectivity required. -/
abbrev Changes (n t : ℕ) := Fin t → Word n → Word n

/-- Bounded real weights on one input. -/
@[expose] def Weight {X : Type} (u : X → ℝ) : Prop := ∀ x, |u x| ≤ 1

/-- Pushing a finite law through a label. -/
@[expose] def marginalLaw {X Y : Type} [Fintype X] (p : X → ℝ) (f : X → Y) (y : Y) :=
  ∑ x, if f x = y then p x else 0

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

end PolylogExtractors

namespace PolylogExtractors
open Classical

/-- Two words of the same length, ordered from left to right. -/
abbrev WordPair (n : ℕ) := Word n × Word n

namespace SplitState

/-- A missing message is a rejection. -/
abbrev Decoder (n m : ℕ) := WordPair n → Option (Word m)

/-- The second argument is a tape of t independent fair bits. -/
abbrev Encoder (n m t : ℕ) := Word m → Word t → WordPair n

/-- Prepend one bit to the stream from a given speaker. -/
@[expose] def prepend {d : ℕ} (bit : ZMod 2) (rest : Word d) : Word (d+1) :=
  Fin.cases (motive := fun _ : Fin (d+1) => ZMod 2) bit rest

/-- Deterministic protocols with a bits available to the left and b to the right.
    Each node chooses a speaker and an arbitrary test of that speaker's state.
    Store the two sent streams separately and pad unused positions with zeros.
    The tree recovers the order and stopping point from these streams. -/
inductive Protocol {n : ℕ} : (a b : ℕ) → (WordPair n → Word a × Word b) → Prop where
  | stop {a b : ℕ} : Protocol (n := n) a b (fun _ => (0, 0))
  | left {a b : ℕ} (send : Word n → ZMod 2)
      (next : ZMod 2 → WordPair n → Word a × Word b)
      (children : ∀ bit, Protocol a b (next bit)) :
      Protocol (a+1) b (fun s =>
        let bit := send s.1
        let t := next bit s
        (prepend bit t.1, t.2))
  | right {a b : ℕ} (send : Word n → ZMod 2)
      (next : ZMod 2 → WordPair n → Word a × Word b)
      (children : ∀ bit, Protocol a b (next bit)) :
      Protocol a (b+1) (fun s =>
        let bit := send s.2
        let t := next bit s
        (t.1, prepend bit t.2))

/-- The outer none marks unchanged states. The inner none records rejection
    after a change. Both local maps may depend on the entire transcript. -/
@[expose] def view {n m ℓ : ℕ} (D : Decoder n m) (L : WordPair n → WordPair ℓ)
    (f g : WordPair ℓ → Word n → Word n) (s : WordPair n) :
    WordPair ℓ × Option (Option (Word m)) :=
  let t := L s
  let r := (f t s.1, g t s.2)
  (t, if r = s then none else some (D r))

/-- The simulator starts with two independent uniform states. -/
@[expose] def independent (n : ℕ) (s : WordPair n) : ℝ :=
  fair n s.1 * fair n s.2

/-- Total variation of finite laws. -/
@[expose] def tv {T : Type} [Fintype T] (p q : T → ℝ) : ℝ :=
  (∑ t, |p t - q t|) / 2

/-- The numerical parameters of a split-state code. -/
structure Params where
  /-- Number of bits in each state. -/
  n : ℕ
  /-- Message length. -/
  m : ℕ
  /-- Bits each party may send. -/
  ℓ : ℕ
  /-- Error exponent. -/
  b : ℕ

/-- The only numerical inputs to the code algorithms. -/
@[expose] def Params.args (p : Params) := [p.n, p.m, p.ℓ, p.b]

/-- Correctness on every tape, exact uniform sampling of the entire decoding
    fiber, and the comparison of the joint views for each fixed message. -/
@[expose] def Works (p : Params) {t : ℕ} (E : Encoder p.n p.m t)
    (D : Decoder p.n p.m) : Prop :=
  (∀ z r, D (E z r) = some z) ∧
  (∀ z s, marginalLaw (fair t) (E z) s =
    if D s = some z then 1 / (Nat.card {x : WordPair p.n // D x = some z} : ℝ) else 0) ∧
  ∀ L : WordPair p.n → WordPair p.ℓ, Protocol p.ℓ p.ℓ L →
    ∀ (f g : WordPair p.ℓ → Word p.n → Word p.n) (z : Word p.m),
      let W := view D L f g
      tv (marginalLaw (fair t) (fun r => W (E z r)))
         (marginalLaw (independent p.n) W) ≤ 1 / (2 : ℝ)^p.b

/-- Both state words packed in one output register, left word first. -/
@[expose] def pack {n : ℕ} (s : WordPair n) : ℕ :=
  number s.1 + 2^n * number s.2

/-- Zero denotes rejection. A successful decoding uses a positive integer. -/
@[expose] def answer {m : ℕ} : Option (Word m) → ℕ
  | none => 0
  | some z => number z + 1

/-- Arbitrary message-dependent encoding laws, with perfect decoding on their
    supports. Each protocol has one comparison law for all messages. Only
    transcript privacy is assumed, with no efficiency or uniformity premise. -/
@[expose] def Converse : Prop :=
  ∀ n m ℓ b : ℕ, 1 ≤ m → 1 ≤ b → 1 ≤ ℓ → ℓ ≤ n →
    ∀ (μ : Word m → WordPair n → ℝ) (D : Decoder n m),
      (∀ z, Source (μ z) 0) →
      (∀ z s, 0 < μ z s → D s = some z) →
      (∀ L : WordPair n → WordPair ℓ, Protocol ℓ ℓ L →
        ∃ q : WordPair ℓ → ℝ, Source q 0 ∧
          ∀ z, tv (marginalLaw (μ z) L) q ≤ 1 / (2 : ℝ)^b) →
      m + ℓ + 2*b ≤ n + 7

end SplitState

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

namespace PolylogExtractors.SplitState
open Classical Finset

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

/-- Code parameters satisfying the gap requirement. -/
abbrev Requests (A C : ℕ) := {p : Params // Room A C p}

/-- The one-report code including the transcript and marker. -/
@[expose] def OneReport (A : ℕ) :=
  (∃ C : ℕ, 1 ≤ C ∧ Family (fun i : Requests A C => i.val) (fun i => i.val.args)
    (fun i => Works i.val)) ∧ Converse

end PolylogExtractors.SplitState

namespace PolylogExtractors.SplitState
open Classical Finset

/-- An unchanged-input marker, a rejection or a decoded word. -/
abbrev Report (m : ℕ) := Option (Option (Word m))

/-- A separate change of each of the two states. -/
abbrev LocalMaps (n : ℕ) := (Word n → Word n) × (Word n → Word n)

/-- Changes selected using the transcript and the preceding reports. -/
abbrev Request (n m ℓ : ℕ) := WordPair ℓ → (i : ℕ) → (Fin i → Report m) → LocalMaps n
variable {n m ℓ : ℕ}

/-- The marker is used only if neither change has altered its state. -/
@[expose] def report (D : Decoder n m) (f : LocalMaps n) (s : WordPair n) : Report m :=
  let z := (f.1 s.1,f.2 s.2)
  if z = s then none else some (D z)

/-- The most recent report comes first, including in the history seen
by the next request. All changes use the original states. -/
@[expose] def history (D : Decoder n m) (F : Request n m ℓ)
    (w : WordPair ℓ) (s : WordPair n) : (i : ℕ) → Fin i → Report m
  | 0 => Fin.elim0
  | t+1 =>
    let h := history D F w s t
    Fin.cons (report D (F w t h) s) h

/-- In a batch, only the number of earlier reports is available. -/
@[expose] def Permitted (feedback : Bool) (F : Request n m ℓ) : Prop :=
  feedback = true ∨ ∀ w t h g, F w t h = F w t g

/-- The messagewise comparison allows arbitrary encoding laws here. -/
@[expose] def PrivateList (p : Params) (feedback : Bool) (t : ℕ)
    (μ : Word p.m → WordPair p.n → ℝ) (D : Decoder p.n p.m) :=
  ∀ (L : WordPair p.n → WordPair p.ℓ), Protocol p.ℓ p.ℓ L →
    ∀ (F : Request p.n p.m p.ℓ), Permitted feedback F → ∀ z,
      let W := fun s => (L s,history D F (L s) s t)
      tv (marginalLaw (μ z) W) (marginalLaw (independent p.n) W) ≤ 1/(2:ℝ)^p.b

/-- Exact sampling and comparison on every message. -/
@[expose] def ManyWorks (p : Params) (feedback : Bool) (t : ℕ)
    {a : ℕ} (E : Encoder p.n p.m a) (D : Decoder p.n p.m) :=
  (∀ z r, D (E z r) = some z) ∧
  (∀ z s, marginalLaw (fair a) (E z) s =
    if D s = some z then 1/(Nat.card {x : WordPair p.n // D x = some z} : ℝ) else 0) ∧
  PrivateList p feedback t (fun z => marginalLaw (fair a) (E z)) D

end PolylogExtractors.SplitState

namespace PolylogExtractors.SplitState
open Classical Finset

/-- The available slack and the two alternative bounds on it. -/
@[expose] def ManyRoom (A C : ℕ) (feedback : Bool) (p : Params) (t : ℕ) :=
  let r := if feedback then t-1 else t/2
  let g := p.n - (p.ℓ + (r+1)*p.m)
  let cost := C*t*(p.b+scale p.n)
  1 ≤ p.m ∧ 1 ≤ p.b ∧ 1 ≤ t ∧ 0 < g ∧
    (cost * scale p.n ^ 4 ≤ g ∨ cost * (t*p.n)^A ≤ g*g^A)

/-- Code parameters and report counts satisfying the gap condition. -/
abbrev ManyCases (A C : ℕ) (feedback : Bool) :=
  {i : Params × ℕ // ManyRoom A C feedback i.1 i.2}

/-- One code algorithm per model, with the number of requests as an input. -/
@[expose] def ManyExplicit (A : ℕ) :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ feedback : Bool,
    Family (fun i : ManyCases A C feedback => i.val.1) (fun i => i.val.1.args ++ [i.val.2])
      (fun i => ManyWorks i.val.1 feedback i.val.2)

/-- The first marker tests any event on one share, even in a batch of length one. -/
@[expose] def MarkerBound :=
  ∀ (p : Params) (t : ℕ) (d : Bool), 2 ≤ p.b → 1 ≤ t →
    ∀ (μ : Word p.m → WordPair p.n → ℝ) (D : Decoder p.n p.m),
      (∀ z, Source (μ z) 0) → (∀ z s, 0 < μ z s → D s = some z) →
      PrivateList p d t μ D → p.m ≤ p.n

/-- No computational or randomness restriction in either converse. -/
@[expose] def ManyConverse :=
  MarkerBound ∧
  ∀ (p : Params) (t : ℕ), 2 ≤ p.m → 2 ≤ p.b → 2 ≤ t →
    ∀ (μ : Word p.m → WordPair p.n → ℝ) (D : Decoder p.n p.m),
      (∀ z, Source (μ z) 0) →
      (∀ z s, 0 < μ z s → D s = some z) →
      (PrivateList p false t μ D → (t+1)*(p.m-1)+2*p.ℓ+2*p.b ≤ 2*p.n+8) ∧
      (PrivateList p true t μ D → t*p.m+p.ℓ+2*p.b ≤ p.n+t+7)

/-- An explicit additive allowance for a batch of t reports. -/
@[expose] def batchSlack (t : ℕ) :=
  Nat.clog 2 (8*(2*t+1)^2*(2^t+4*t+7)+1)

/-- Sampling uniformly within each decoder fiber uses exactly 2n−m fair bits.
No bound on evaluation time is imposed. -/
@[expose] def RandomBatch :=
  ∀ t : ℕ, 1 ≤ t → ∀ p : Params, 1 ≤ p.n → 1 ≤ p.m → 1 ≤ p.b →
    (t+1)*p.m+2*p.ℓ+2*p.b+batchSlack t ≤ 2*p.n →
    p.m+p.ℓ+2*p.b+Nat.clog 2 (2*p.n)+batchSlack t ≤ p.n →
    ∃ (E : Encoder p.n p.m (2*p.n-p.m)) (D : Decoder p.n p.m), ManyWorks p false t E D

end PolylogExtractors.SplitState

namespace PolylogExtractors.SplitState
open Classical Finset
variable {n m t : ℕ}

/-- Apply each pair of local maps to the original pair of states. -/
@[expose] def decodedList (D : WordPair n → Word m) (F : Fin t → LocalMaps n)
    (s : WordPair n) (i : Fin t) : Word m :=
  D ((F i).1 s.1, (F i).2 s.2)

/-- A simulator may output a literal symbol or request a copy of the input. -/
@[expose] def substitute (z : Word m) (u : Fin t → Option (Word m)) (i : Fin t) : Word m :=
  (u i).getD z

/-- The simulator may depend on the list of maps, but must serve every message. -/
@[expose] def CopySymbols (t : ℕ) (μ : Word m → WordPair n → ℝ) (D : WordPair n → Word m)
    (ε : ℝ) :=
  ∀ F : Fin t → LocalMaps n, ∃ ρ : (Fin t → Option (Word m)) → ℝ,
    Source ρ 0 ∧ ∀ z, tv (marginalLaw (μ z) (decodedList D F))
      (marginalLaw ρ (substitute z)) ≤ ε

/-- At zero communication, the marker comparison implies the usual simulation
guarantee after choosing a fixed value for rejection. The converse permits
arbitrary simulation laws and arbitrary correct encoding laws. -/
@[expose] def OneToMany :=
  (∀ (n m t b : ℕ) (μ : Word m → WordPair n → ℝ) (D : Decoder n m),
    (∀ z, Source (μ z) 0) → (∀ z s, 0 < μ z s → D s = some z) →
    PrivateList ⟨n,m,0,b⟩ false t μ D →
    ∀ r : Word m, CopySymbols t μ (fun s => (D s).getD r) (1/(2:ℝ)^b)) ∧
  (∀ (n m t b : ℕ), 2 ≤ m → 2 ≤ t → 4 ≤ b →
    ∀ (μ : Word m → WordPair n → ℝ) (D : WordPair n → Word m),
    (∀ z, Source (μ z) 0) → (∀ z s, 0 < μ z s → D s = z) →
    CopySymbols t μ D (1/(2:ℝ)^b) → (t+1)*(m-1)+2*b ≤ 2*n+8)

end PolylogExtractors.SplitState

namespace PolylogExtractors.Paper
open Classical Finset

/-- An exact sampler with transcript, marker and matching converse. -/
@[expose] def coding : Prop :=
  ∃ A, 1 ≤ A ∧ JointSeed A ∧ SplitState.OneReport A

/-- One uniform algorithm in each model for every positive number of reports. -/
@[expose] def feedback : Prop :=
  ∃ A, 1 ≤ A ∧ JointSeed A ∧ SplitState.OneReport A ∧ SplitState.ManyExplicit A

/-- Limits on message length, communication and error for both models. -/
@[expose] def reportsBound : Prop :=
  SplitState.ManyConverse

/-- At zero communication the batch inequality also holds with copies for b ≥ 4. -/
@[expose] def oneToMany : Prop :=
  SplitState.OneToMany

/-- Exact sampling within each decoder fiber of a batch code uses 2n−m fair bits. -/
@[expose] def batch : Prop :=
  SplitState.RandomBatch

open SplitState in
/-- The communication and accuracy cost, even with no transcript. -/
@[expose] def reportCost : Prop :=
  ∀ (p : Params) (t : ℕ) (d : Bool), 1 ≤ t → 1 ≤ p.m → 2 ≤ p.b → p.ℓ ≤ p.n →
    ∀ (μ : Word p.m → WordPair p.n → ℝ) (D : Decoder p.n p.m),
      (∀ z, Source (μ z) 0) → (∀ z x, 0 < μ z x → D x = some z) →
      PrivateList p d t μ D →
      p.m+p.ℓ+2*p.b ≤ p.n+8 ∧
      (d = false → (t+1)*p.m+2*p.ℓ+2*p.b ≤ 2*p.n+t+11) ∧
      (d = true → t*p.m+p.ℓ+2*p.b ≤ p.n+t+7)

open SplitState in
/-- Every fixed fractional margin permits exponentially small error.
The encoder and decoder programs are independent of the chosen margin. -/
@[expose] def capacity : Prop :=
  reportCost ∧ ∃ A C : ℕ, 1 ≤ A ∧ 1 ≤ C ∧
    (∀ d : Bool,
      Family (fun i : ManyCases A C d => i.val.1) (fun i => i.val.1.args ++ [i.val.2])
        (fun i => ManyWorks i.val.1 d i.val.2)) ∧
    ∀ t q : ℕ, 1 ≤ t → 1 ≤ q → ∃ v N : ℕ, 1 ≤ v ∧
      ∀ p : Params, N ≤ p.n → 1 ≤ p.m → 1 ≤ p.b → v*p.b ≤ p.n →
        (∀ d : Bool,
          let a := if d then t else t/2+1
          p.n ≤ q*(p.n-(p.ℓ+a*p.m)) → ManyRoom A C d p t) ∧
        (p.n ≤ q*(2*p.n-((t+1)*p.m+2*p.ℓ)) →
          ∃ (E : Encoder p.n p.m (2*p.n-p.m)) (D : Decoder p.n p.m),
            ManyWorks p false t E D)

end PolylogExtractors.Paper

section CodingLimits

namespace PolylogExtractors.Paper

open Filter SplitState in
open scoped Topology in
/-- The limiting rate bound already holds at error at most one quarter.
The encoding law and decoder may vary with the state length. -/
@[expose] def capacityUpper : Prop :=
  ∀ (t : ℕ) (d : Bool) (ℓ m : ℕ → ℕ) (α R : ℝ), 1 ≤ t → α < 1 →
    Tendsto (fun n => (ℓ n : ℝ)/n) atTop (𝓝 α) →
    Tendsto (fun n => (m n : ℝ)/(2*(n : ℝ))) atTop (𝓝 R) →
    (∀ᶠ n : ℕ in atTop, 1 ≤ m n ∧
      ∃ (b : ℕ) (μ : Word (m n) → WordPair n → ℝ) (D : Decoder n (m n)),
        2 ≤ b ∧ (∀ z, Source (μ z) 0) ∧ (∀ z x, 0 < μ z x → D x = some z) ∧
        PrivateList ⟨n,m n,ℓ n,b⟩ d t μ D) →
    R ≤ (1-α)/((if d then 2*t else t+1 : ℕ) : ℝ)

end PolylogExtractors.Paper

open Filter
open scoped Topology

namespace PolylogExtractors.SplitState

/-- Round the message length down. Natural division rounds the precision down
with a fixed positive denominator, so the limiting error exponent is positive. -/
@[expose] def Achieves (ℓ : ℕ → ℕ) (R : ℝ) (goal : Params → Prop) : Prop :=
  let m := fun n : ℕ => ⌊2*R*(n:ℝ)⌋₊
  ∃ v : ℕ, 1 ≤ v ∧
    Tendsto (fun n => (m n : ℝ)/(2*(n:ℝ))) atTop (𝓝 R) ∧
    Tendsto (fun n : ℕ => ((n/v : ℕ):ℝ)/n) atTop (𝓝 (1/(v:ℝ))) ∧
    ∀ᶠ n in atTop, ℓ n ≤ n ∧ 1 ≤ m n ∧ 1 ≤ n/v ∧ goal ⟨n,m n,ℓ n,n/v⟩

end PolylogExtractors.SplitState

namespace PolylogExtractors.Paper

open SplitState

/-- The programs are fixed before the limiting rate and communication budget.
The three conclusions cover feedback, explicit batches and unrestricted batches. -/
@[expose] def achievableRates : Prop :=
  ∃ A C : ℕ, 1 ≤ A ∧ 1 ≤ C ∧
    (∀ d : Bool,
      Family (fun i : ManyCases A C d => i.val.1) (fun i => i.val.1.args ++ [i.val.2])
        (fun i => ManyWorks i.val.1 d i.val.2)) ∧
    ∀ t : ℕ, 1 ≤ t → ∀ (α : ℝ) (ℓ : ℕ → ℕ) (R : ℝ), α < 1 →
      Tendsto (fun n => (ℓ n : ℝ)/n) atTop (𝓝 α) → 0 < R →
      (R < (1-α)/(2*(t:ℝ)) → Achieves ℓ R (fun p => ManyRoom A C true p t)) ∧
      (R < (1-α)/(if t % 2 = 1 then (t:ℝ)+1 else (t:ℝ)+2) →
        Achieves ℓ R (fun p => ManyRoom A C false p t)) ∧
      (R < (1-α)/((t:ℝ)+1) → Achieves ℓ R (fun p =>
        ∃ (E : Encoder p.n p.m (2*p.n-p.m)) (D : Decoder p.n p.m), ManyWorks p false t E D))

end PolylogExtractors.Paper

end CodingLimits

namespace PolylogExtractors.Verified

/-- Theorem 17.1 (`thm:code`). Uniform codes give exact sampling and protection of one report, with
a converse. -/
theorem coding : Paper.coding := by sorry

/-- Theorem 17.2 (`thm:feedback`). One uniform code algorithm per model covers all positive report
counts. -/
theorem feedback : Paper.feedback := by sorry

/-- Theorem 17.2 (`thm:feedback`). Both models impose upper bounds on message length even with
arbitrary encoding laws. -/
theorem reportsBound : Paper.reportsBound := by sorry

/-- §17.5 (`sec:feedback`). At zero communication a simulator with copies satisfies the
batch inequality for b ≥ 4. -/
theorem oneToMany : Paper.oneToMany := by sorry

/-- Proposition 17.3 (`prop:batch`). Uniform sampling in each decoder fiber uses exactly
2n−m fair bits. -/
theorem batch : Paper.batch := by sorry

/-- Corollary 17.4 (`cor:capacity`). Finite converse bounds and uniform achievability
for every fixed positive fractional slack. -/
theorem capacity : Paper.capacity := by sorry

/-- Corollary 17.4. The finite converse bounds the limit for arbitrary encoding laws. -/
theorem capacityUpper : Paper.capacityUpper := by sorry

/-- Corollary 17.4. The messages and precisions have the asserted limiting rates. -/
theorem achievableRates : Paper.achievableRates := by sorry

end PolylogExtractors.Verified
