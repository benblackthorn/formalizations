module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Probability laws, rank tests and the model of computation -/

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
scoped instance hundred : Nat.AtLeastTwo 100 := inferInstance

end PolylogExtractors.Numerals

open scoped PolylogExtractors.Numerals

section PEModel

open Classical

namespace PolylogExtractors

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

end PEModel

section PEGridClaim

namespace PolylogExtractors.Grid

/-- The entry is either zero or one. The first coordinate is the output
    index and the second is the input index. -/
abbrev Pattern (w : ℕ) := Fin w → Fin w → Bool

/-- At most one input for each output, and at most one output for each input. -/
@[expose] def Partial {w : ℕ} (P : Pattern w) : Prop :=
  (∀ i j k, P i j = true → P i k = true → j = k) ∧
  (∀ i j k, P j i = true → P k i = true → j = k)

/-- Interpret a pattern over the specified field. -/
@[expose] def act (K : Type) [Field K] {w : ℕ} (P : Pattern w) :
    (Fin w → K) →ₗ[K] (Fin w → K) :=
  Matrix.mulVecLin (Matrix.of fun i j => if P i j then (1 : K) else 0)

/-- Numeric arguments for the entry algorithm. -/
abbrev Query (d : ℕ) := (w : ℕ) × Fin d × Fin w × Fin w

/-- A single program supplies each entry in a constant-size list at every
    dimension. The same list works in all characteristics. -/
@[expose] def DimensionExpansion : Prop :=
  ∃ d : ℕ, 1 ≤ d ∧ ∃ P : (w : ℕ) → Fin d → Pattern w,
    Program (fun x : Query d => x.1)
      (fun x => registers [x.1, x.2.1.val, x.2.2.1.val, x.2.2.2.val])
      (fun x => (P x.1 x.2.1 x.2.2.1 x.2.2.2).toNat) ∧
    ∀ w : ℕ, 1 ≤ w →
      (∀ i, Partial (P w i)) ∧
      (∃ i, ∀ x y, P w i x y = decide (x = y)) ∧
      ∀ (K : Type) [Field K] (W : Submodule K (Fin w → K)),
        let r := Module.finrank K W
        let W' := ⨆ i, W.map (act K (P w i))
        min r (w - r) ≤ 100000 * (Module.finrank K W' - r)

end PolylogExtractors.Grid

end PEGridClaim

section PEStatements

open Classical

namespace PolylogExtractors

/-- Parameters of the exact-length theorem. -/
structure Accuracy extends Context where
  /-- Desired exponent. -/
  b : ℕ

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

/-- Dimensions and accuracy of a strong hash family. -/
structure Hash where
  /-- Domain in bits. -/
  n : ℕ
  /-- Source entropy. -/
  k : ℕ
  /-- Error exponent. -/
  u : ℕ
  /-- Nonempty words. -/
  hn : 0 < n
  /-- Available entropy. -/
  hk : k ≤ n
  /-- Positive accuracy exponent. -/
  hu : 1 ≤ u

/-- The hash parameters supplied to the program. -/
@[expose] def Hash.args (p : Hash) := [p.n,p.k,p.u]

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

namespace ListCase

/-- Read a natural number in binary, least significant coordinate first. -/
@[expose] def unpack (d x : ℕ) : Word d := fun i => ↑(x / 2^i.val)

end ListCase

/-- Input length before extraction. -/
@[expose] def capacity (n : ℕ) (m : Mode) := Disclosure.ambient m n

/-- The output determines the pair, or determines the unknown summand
    once either summand is given. The latter condition also makes sense
    for a competitor with separate access to the inputs. -/
@[expose] def Reveals {n m : ℕ} (mode : Mode) (F : Word n → Word n → Word m) : Prop :=
  bif mode then (∀ x, Function.Injective (F x)) ∧ ∀ y, Function.Injective (fun x => F x y)
  else Function.Injective (Function.uncurry F)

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

end PEStatements

section PECodingStatement

open Classical

namespace PolylogExtractors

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

end PECodingStatement

section PELiftSparse

open Classical

namespace PolylogExtractors.Lift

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

end PELiftSparse

section PESeedLemmas

open Classical

namespace PolylogExtractors

/-- For positive V this is 1 plus the ceiling of log₂ max(1,j/V).
    Rounding the ratio up before taking the ceiling logarithm is exact. -/
@[expose] def readRatio (V j : ℕ) : ℕ :=
  1 + Nat.clog 2 (max 1 ((j + V - 1) / V))

/-- The programs get the numerical parameters and, for evaluation,
    the seed and the input word. The entire seed is retained in the test. -/
@[expose] def ExplicitRead {I : Type} (p : I → Hash) (out cap : I → ℕ)
    (args : I → List ℕ) : Prop :=
  ∃ s : I → ℕ, (∀ i, s i ≤ cap i) ∧
    Program (fun i => (p i).n) (fun i => registers (args i)) s ∧
    ∃ E : (i : I) → Word (s i) → Word (p i).n → Word (out i),
      (∀ i, Strong (E i) (p i).k (p i).u) ∧
      Program (fun z : (i : I) × Word (s i) × Word (p i).n => (p z.1).n)
        (fun z => registers (args z.1 ++ [number z.2.1, number z.2.2]))
        (fun z => number (E z.1 z.2.1 z.2.2))

/-- At each integer precision the approximating matrix may differ.
    Disagreement is measured in the product input law. -/
@[expose] def WalshApproximation {X Y : Type} [Fintype X] [Fintype Y]
    (μ : X → ℝ) (ν : Y → ℝ) (F : X → Y → ℝ) (D s : ℝ) : Prop :=
  ∀ k : ℕ, s ≤ k → ∃ M : Matrix X Y ℂ,
    (M.rank : ℝ) ≤ (2:ℝ) ^ (D*k) ∧
    (∑ x, ∑ y, if M x y = (F x y : ℂ) then 0 else μ x * ν y) ≤ 1/(2:ℝ)^k

/-- The ambient dimension sets the lower bound on p. The total number
    T of words includes the distinguished word. -/
structure AdviceRequest where
  /-- Ambient dimension. -/
  n : ℕ
  /-- Maximum number of words. -/
  T : ℕ
  /-- Half the advice length. -/
  p : ℕ
  /-- Answer length. -/
  d : ℕ
  /-- Positive dimension for the logarithmic scale. -/
  hn : 1 ≤ n
  /-- There is a distinguished word. -/
  hT : 1 ≤ T
  /-- Minimum advice parameter. -/
  hp : scale n ≤ p
  /-- Positive answer length. -/
  hd : 1 ≤ d
  /-- Maximum answer length. -/
  hdp : d ≤ p

/-- Numerical inputs to the affine comparison. -/
@[expose] def AdviceRequest.args (i : AdviceRequest) := [i.n, i.T, i.p, i.d]

/-- Half of the least admissible degree at least 16(q + 1). -/
@[expose] def advicePower (q : ℕ) : ℕ := 3 ^ Nat.clog 3 (8*(q+1))

/-- The generator has order 27v. The two distinct advice values are
    in the subfield of size Q, identified by the equation z^Q = z. -/
@[expose] def slopePair {K : Type} [Field K] (v : ℕ) (θ z z' : K) : Prop :=
  let Q : ℕ := 2^(2*v)
  θ^(27*v) = 1 ∧ (∀ j : ℕ, 0 < j → j < 27*v → θ^j ≠ 1) ∧
  z^Q = z ∧ z'^Q = z' ∧ z ≠ z'

/-- Membership in W_z in the basis of powers of θ. Coordinates one
    through seven are free, coordinate zero vanishes and x₈ = x₆ + z x₃. -/
@[expose] def slopeMember {K : Type} [Field K] (Q : ℕ) (θ z x : K) : Prop :=
  ∃ a : Fin 7 → K, (∀ i, (a i)^Q = a i) ∧
    x = (∑ i, a i * θ^(i.val+1)) + (a 5 + z * a 2) * θ^8

/-- Lemma 5.2. The Frobenius power and invertible fractional linear map
    are fixed before counting. A pole contributes no match. -/
@[expose] def SlopeSeparation : Prop :=
  ∀ n p q : ℕ, 1 ≤ n → scale n ≤ p → 2*p ≤ q →
    let v := advicePower q
    let Q : ℕ := 2^(2*v)
    ∀ (F : Type) [Field F] [Fintype F], Fintype.card F = Q^9 →
    ∀ θ z z' : F, slopePair v θ z z' →
    ∀ (j : ℕ) (a b c d : F), a*d ≠ b*c →
      Nat.card {x : F // slopeMember Q θ z x ∧
        let t := x^(2^j : ℕ)
        c*t+d ≠ 0 ∧ slopeMember Q θ z' ((a*t+b)/(c*t+d))} ≤ 9*Q^6

/-- A point of G_x is uniquely indexed by its first coordinate.
    Count the points in the image intersection, allowing any preimage. -/
@[expose] def graphIntersection {L : Type} [Field L]
    (T : (L × L) →+ (L × L)) (x y : L) : ℕ :=
  Nat.card {a : L // ∃ b : L, T (b, y*b) = (a, x*a)}

/-- Lemma 5.3. L contains the field of size Q^9. The additive maps
    are precisely the binary linear maps, with no invertibility condition. -/
@[expose] def GraphAlignment : Prop :=
  ∀ n p q : ℕ, 1 ≤ n → scale n ≤ p → 2*p ≤ q →
    let v := advicePower q
    let Q : ℕ := 2^(2*v)
    ∀ w r : ℕ, 1 ≤ r → 32*r ≤ w → 9*(2*v) ∣ w →
    ∀ (L : Type) [Field L] [Fintype L], Fintype.card L = 2^w →
    ∀ θ z z' : L, slopePair v θ z z' →
    ∀ T : (L × L) →+ (L × L),
      Nat.card {x : L // slopeMember Q θ z x ∧
        ∃ y : L, slopeMember Q θ z' y ∧ 2^(w-r) < graphIntersection T x y} ≤ 10*Q^6

/-- Clearing k from the denominator gives n ≥ (2n/k)^A exactly. -/
structure DirectionCase (A : ℕ) where
  /-- Input dimension. -/
  n : ℕ
  /-- Twice the threshold on the subspace dimension. -/
  k : ℕ
  /-- The ratio n/k is defined. -/
  hk : 1 ≤ k
  /-- The ratio is at least one. -/
  hkn : k ≤ n
  /-- Dimension threshold for the list construction. -/
  large : (2*n)^A ≤ n*k^A

/-- The dimensions are compared after clearing the factors two and ten. -/
@[expose] def DirectionList {n m r : ℕ} (k : ℕ)
    (P : Fin r → Word n →ₗ[ZMod 2] Word m) : Prop :=
  ∀ U : Submodule (ZMod 2) (Word n), k ≤ 2 * Module.finrank (ZMod 2) U →
    ∃ j, 9*m ≤ 10 * Module.finrank (ZMod 2) (U.map (P j))

/-- Lemma 8.2. The exponent in the size bounds is absolute, and m is
    twice an admissible degree. One program evaluates any listed map. -/
@[expose] def LinearDirections : Prop :=
  ∃ A C : ℕ, 1 ≤ A ∧ 1 ≤ C ∧ ∃ m r : DirectionCase A → ℕ,
    (∀ i, (∃ j : ℕ, m i = 4 * 3^j) ∧
      i.n * i.k^C ≤ m i * (2*i.n)^C ∧ 1 ≤ r i ∧ r i * i.k^C ≤ (2*i.n)^C) ∧
    Program (fun i : DirectionCase A => i.n) (fun i => registers [i.n, i.k]) m ∧
    Program (fun i : DirectionCase A => i.n) (fun i => registers [i.n, i.k]) r ∧
    ∃ P : (i : DirectionCase A) → Fin (r i) → Word i.n →ₗ[ZMod 2] Word (m i),
      (∀ i, DirectionList i.k (P i)) ∧
      Program (fun z : (i : DirectionCase A) × Fin (r i) × Word i.n => z.1.n)
        (fun z => registers [z.1.n, z.1.k, z.2.1.val, number z.2.2])
        (fun z => number (P z.1 z.2.1 z.2.2))

end PolylogExtractors

end PESeedLemmas

section PESelectionStatement

open Classical

namespace PolylogExtractors

/-- The fractional entropy loss in the two marginal bounds. -/
@[expose] def tagSlack : ℝ := 1 / 3^36

/-- One word consists of the pairs of field elements in the local product. -/
abbrev TagData (f l : ℕ) := Fin l → Word f × Word f

/-- Addresses and data at all active sites of one input. -/
abbrev TagInput (e f l h : ℕ) := Fin h → Word e × TagData f l

/-- Multiplication in a field of size 2^f, in a fixed binary basis. -/
@[expose] def BinaryFieldProduct {f : ℕ} (mul : Word f → Word f → Word f) : Prop :=
  ∃ (K : Type) (_ : Field K) (enc : K ≃+ Word f),
    ∀ x y : K, mul (enc x) (enc y) = enc (x*y)

/-- The coefficient times the sum of the paired products at this site. -/
@[expose] def taggedProduct {e f l : ℕ} (mul : Word f → Word f → Word f)
    (c : Word (e/2) → Word e → Word f) (i : Word (e/2)) (z : Word e × TagData f l) :=
  mul (c i z.1) (∑ j, mul (z.2 j).1 (z.2 j).2)

/-- The two marginal caps on the same g sites. Within each input the
    addresses, data and remaining sites may be arbitrarily dependent. -/
@[expose] def TagCaps {e f l h g : ℕ} (G : Fin g ↪ Fin h)
    (p : TagInput e f l h → ℝ) : Prop :=
  Source p 0 ∧
  (∀ a : Fin g → Word e, marginalLaw p (fun x j => (x (G j)).1) a ≤
    (2:ℝ) ^ (-((1-tagSlack) * g * e))) ∧
  (∀ z : Fin g → TagData f l, marginalLaw p (fun x j => (x (G j)).2) z ≤
    (2:ℝ) ^ (-((1-tagSlack) * g * (2*f*l : ℕ))))

/-- The half-site estimate, including odd support by reserving a spare tag.
    The two weights can be complex and need no normalization. -/
@[expose] def TagCorrelation {e f : ℕ} (l : ℕ) (mul : Word f → Word f → Word f)
    (c : Word (e/2) → Word e → Word f) : Prop :=
  ∀ h g : ℕ, 1 ≤ g → g = (h+1)/2 → 2*g ≤ 2^(e/2) →
  ∀ (i : Fin h ↪ Word (e/2)) (G : Fin g ↪ Fin h)
    (β : Fin h → Word f →ₗ[ZMod 2] ZMod 2)
    (p q : TagInput e f l h → ℝ) (u v : TagInput e f l h → ℂ),
    (∀ j, β j ≠ 0) → TagCaps G p → TagCaps G q →
    (∀ x, ‖u x‖ ≤ 1) → (∀ y, ‖v y‖ ≤ 1) →
    ‖∑ x, ∑ y, (p x : ℂ) * (q y : ℂ) * u x * v y *
      ∏ j, if β j (taggedProduct mul c (i j) (x j + y j)) = 0
             then (1:ℂ) else -1‖ ≤ (2:ℝ) ^ (-(tagSlack * g * e / 2))

/-- The field degree is 3e/2 and belongs to the admissible sequence. -/
abbrev TagSizes (e₀ : ℕ) :=
  {e : ℕ // e₀ ≤ e ∧ Even e ∧ ∃ j : ℕ, 3*e/2 = 2*3^j}

/-- Width of one row index, E(C₀Λ). -/
@[expose] def selectorWidth (C₀ n : ℕ) : ℕ := 2 * 3 ^ Nat.clog 3 (C₀ * scale n)

/-- The selector takes an n-bit word and returns s bits. -/
structure SelectorSize where
  /-- Input length. -/
  n : ℕ
  /-- Length of the list of row indices in bits. -/
  s : ℕ

/-- All positive multiples of the row width, including lengths exceeding n. -/
abbrev SelectorCases (C₀ : ℕ) :=
  {p : SelectorSize // 1 ≤ p.n ∧ selectorWidth C₀ p.n ∣ p.s ∧ selectorWidth C₀ p.n ≤ p.s}

/-- Domination of every event with either summand disclosed. The comparison
    keeps that summand and replaces the selector answer by fresh uniform bits. -/
@[expose] def SelectorDomination {n s : ℕ} (C : ℕ) (σ : Word n → Word s) : Prop :=
  ∀ p q : Word n → ℝ, Source p (C*s*scale n^2) → Source q (C*s*scale n^2) →
  ∀ Z : Word n → Word n → Word n,
    (Z = (fun x _ => x) ∨ Z = (fun _ y => y)) →
    ∀ D : Word n → Word s → Prop,
      (∑ x, ∑ y, if D (Z x y) (σ (x+y)) then p x * q y else 0) ≤
        (2:ℝ)^(9*s/100 : ℕ) * (∑ x, ∑ y, p x * q y *
          ∑ z, if D (Z x y) z then fair s z else 0) + 1/(2:ℝ)^(2*s)

end PolylogExtractors

end PESelectionStatement

section PEDenseTrace

namespace PolylogExtractors.Dense.Weil

open Polynomial Finset

variable {F : Type*} [Field F] {Q H ν j : ℕ}

/-- The absolute trace, regarded as taking values in the extension field. -/
@[expose] def tr (ν : ℕ) (x : F) := ∑ i ∈ range ν, x^(2^i)

end PolylogExtractors.Dense.Weil

end PEDenseTrace

section PEJointChangesTilt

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

end PEJointChangesTilt

section PEJoint

open Classical Finset

namespace PolylogExtractors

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

/-- Seed entropy cost before rank factors, growing as `(R+1)⁴⌈log₂(2(R+1))⌉` with list size. -/
@[expose] def Seed.price (p : Seed) : ℕ :=
  (scale p.n + p.a + p.d) * (p.R+1)^4 * Nat.clog 2 (2*(p.R+1))

/-- Seed requests with positive `n`, `a` and `d` and `1 ≤ k ≤ n` meeting either cost bound in
`sufficient`. -/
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

end PEJoint

section PEStagger

namespace PolylogExtractors

/-- Lemma 3.1. The seed bound for the first read is independent of the
requested length. The second read prints all but eight precision blocks. -/
@[expose] def StaggeredReads : Prop :=
  let A := {i : Hash × ℕ // scale i.1.n ≤ i.1.u ∧
    max (10*i.2) (i.2 + 4*i.1.u) ≤ i.1.k}
  let B := {p : Hash // scale p.n ≤ p.u ∧ 8*p.u ≤ p.k}
  ∃ C : ℕ, 1 ≤ C ∧
    ExplicitRead (fun i : A => i.val.1) (fun i => i.val.2)
      (fun i => 2^150 * i.val.1.u)
      (fun i => i.val.1.args ++ [i.val.2]) ∧
    ExplicitRead (fun i : B => i.val) (fun i => i.val.k - 8*i.val.u)
      (fun i => C * i.val.u * readRatio i.val.u i.val.k)
      (fun i => i.val.args)

end PolylogExtractors

end PEStagger

section PEMaskTagClaim

open Classical

namespace PolylogExtractors

/-- This site is the sole occurrence of the given tag at this summed address. -/
@[expose] def TagSingle {e h : ℕ} (i : Fin h → Word (e/2))
    (a : Fin h → Word e) (j : Fin h) : Prop :=
  ∀ k, i k = i j → a k = a j → k = j

/-- Repeated tags are allowed. The address mask can be nonzero only if at least
one percent of the controlled sites have unique tag and address pairs. -/
@[expose] def MaskTagCorrelation {e f : ℕ} (l : ℕ) (mul : Word f → Word f → Word f)
    (c : Word (e/2) → Word e → Word f) : Prop :=
  ∀ h g : ℕ, 1 ≤ g → g = (h+1)/2 → 2*g ≤ 2^(e/2) →
  ∀ (i : Fin h → Word (e/2)) (G : Fin g ↪ Fin h)
    (β : Fin h → Word f →ₗ[ZMod 2] ZMod 2)
    (p q : TagInput e f l h → ℝ) (u v : TagInput e f l h → ℂ)
    (M : (Fin h → Word e) → (Fin h → Word e) → ℂ),
    (∀ j, β j ≠ 0) → TagCaps G p → TagCaps G q →
    (∀ x, ‖u x‖ ≤ 1) → (∀ y, ‖v y‖ ≤ 1) →
    (∀ a b, ‖M a b‖ ≤ 1) →
    (∀ a b, M a b ≠ 0 → g ≤ 100 * (Finset.univ.filter fun j => TagSingle i (a+b) (G j)).card) →
    ‖∑ x, ∑ y, (p x : ℂ) * (q y : ℂ) * u x * v y *
      M (fun j => (x j).1) (fun j => (y j).1) *
      ∏ j, if β j (taggedProduct mul c (i j) (x j + y j)) = 0
             then (1:ℂ) else -1‖ ≤ (2:ℝ) ^ (-(tagSlack * g * e / 2))

/-- The same two programs serve all numbers of sites and data widths, both
with distinct tags and with repeated tags under the address condition. -/
@[expose] def MaskTaggedProducts : Prop :=
  ∃ e₀ l₀ : ℕ, 1 ≤ e₀ ∧ 1 ≤ l₀ ∧
  ∃ (mul : (e : TagSizes e₀) → Word (3*e.val/2) → Word (3*e.val/2) → Word (3*e.val/2))
    (c : (e : TagSizes e₀) → Word (e.val/2) → Word e.val → Word (3*e.val/2)),
    (∀ e, BinaryFieldProduct (mul e) ∧ (∀ i a, c e i a ≠ 0) ∧
      ∀ l : ℕ, l₀ ≤ l → TagCorrelation l (mul e) (c e) ∧ MaskTagCorrelation l (mul e) (c e)) ∧
    Program (fun z : (e : TagSizes e₀) × Word (3*e.val/2) × Word (3*e.val/2) => 2^z.1.val)
      (fun z => registers [z.1.val,number z.2.1,number z.2.2])
      (fun z => number (mul z.1 z.2.1 z.2.2)) ∧
    Program (fun z : (e : TagSizes e₀) × Word (e.val/2) × Word e.val => 2^z.1.val)
      (fun z => registers [z.1.val,number z.2.1,number z.2.2])
      (fun z => number (c z.1 z.2.1 z.2.2))

end PolylogExtractors

end PEMaskTagClaim

section PEMultiPick

open Classical

namespace PolylogExtractors

/-- One real matrix tests all prescribed answers. The approximation can depend
on the product law, the labels, the answers and the requested precision.
The labels carried by a single input may depend on one another arbitrarily. -/
@[expose] def MultiSelectorRank {n s : ℕ} (L : ℝ) (σ : Word n → Word s) : Prop :=
  ∀ T H : ℕ, 1 ≤ T → T ≤ n → T * s ≤ H →
  ∀ (X Y : Type) [Fintype X] [Fintype Y] (p : X → ℝ) (q : Y → ℝ),
    Source p 0 → Source q 0 →
  ∀ (x : Fin T → X → Word n) (y : Fin T → Y → Word n) (w : Fin T → Word s),
    ∃ M : Matrix X Y ℝ,
    (M.rank : ℝ) ≤ (2 : ℝ) ^ (L * H * (scale n : ℝ)^2) ∧
    (∑ u, ∑ v, if M u v = (if ∀ i, σ (x i u + y i v) = w i then 1 else 0)
      then 0 else p u * q v) ≤ 1 / (2 : ℝ)^H

/-- One uniform algorithm supplies both domination with either summand disclosed
and the simultaneous rank bound on every product of finite input laws. -/
@[expose] def JointProjectionSelector : Prop :=
  ∃ C₀ C : ℕ, 1 ≤ C₀ ∧ 1 ≤ C ∧ ∃ L : ℝ, 0 < L ∧
  ∃ σ : (p : SelectorCases C₀) → Word p.val.n → Word p.val.s,
    (∀ p, SelectorDomination C (σ p) ∧ MultiSelectorRank L (σ p)) ∧
    Program (fun z : (p : SelectorCases C₀) × Word p.val.n => z.1.val.n + z.1.val.s)
      (fun z => registers [z.1.val.n,z.1.val.s,number z.2])
      (fun z => number (σ z.1 z.2))

end PolylogExtractors

end PEMultiPick
