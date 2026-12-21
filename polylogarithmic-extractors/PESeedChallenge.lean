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

/-! # Seeds, advice and projections

The seed must work for every permitted weight and list of changes. Words are binary vectors. The
expansion statement allows every field. Uniform constructions use the arithmetic program model
below.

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

namespace PolylogExtractors
open Classical

/-- Separate changes, with neither linearity nor injectivity required. -/
abbrev Changes (n t : ℕ) := Fin t → Word n → Word n

/-- The sign of the binary scalar product. -/
@[expose] def phase {n : ℕ} (x y : Word n) : ℝ :=
  sign ((∑ i, x i * y i) = 0)

/-- Bounded real weights on one input. -/
@[expose] def Weight {X : Type} (u : X → ℝ) : Prop := ∀ x, |u x| ≤ 1

/-- Pushing a finite law through a label. -/
@[expose] def marginalLaw {X Y : Type} [Fintype X] (p : X → ℝ) (f : X → Y) (y : Y) :=
  ∑ x, if f x = y then p x else 0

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

end PolylogExtractors

namespace PolylogExtractors
open Classical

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

namespace PolylogExtractors
open Classical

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

namespace PolylogExtractors
open Classical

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

namespace PolylogExtractors
open Classical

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

namespace PolylogExtractors
open Classical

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

namespace PolylogExtractors
open Classical
variable {X Y Z : Type} {n f g h r : X → ℕ} {m : Y → ℕ}
  {v : X → ℕ → ℕ} {w : Y → ℕ → ℕ} {π : Y → X}

/-- Zero beyond the end of a word. -/
@[expose] def digit {n : ℕ} (x : Word n) (i : ℕ) : ZMod 2 :=
  if hi : i < n then x ⟨i,hi⟩ else 0

/-- d consecutive bits starting at position b. -/
@[expose] def window {n : ℕ} (d b : ℕ) (x : Word n) : Word d :=
  fun i => digit x (b+i.val)

end PolylogExtractors

namespace PolylogExtractors.Directions
open Module
variable {n d w : ℕ}

/-- Binary linear maps between the given word spaces. -/
abbrev Lin (n w : ℕ) := Word n →ₗ[ZMod 2] Word w

end PolylogExtractors.Directions

namespace PolylogExtractors.Directions
variable {A : ℕ} {m r : DirectionCase A → ℕ}

/-- Parameters, index of a map and input word for one evaluation. -/
abbrev CallsFor (r : DirectionCase A → ℕ) :=
  (i : DirectionCase A) × Fin (r i) × Word i.n

/-- Registers describing the list dimensions. -/
abbrev listArgs (i : DirectionCase A) := registers [i.n, i.k]

/-- Registers describing a particular evaluation. -/
abbrev callArgs (z : CallsFor r) :=
  registers [z.1.n, z.1.k, z.2.1.val, number z.2.2]

/-- The uniform program clause from LinearDirections. -/
@[expose] def Computed (P : (i : DirectionCase A) → Fin (r i) → Lin i.n (m i)) : Prop :=
  Program (fun z : CallsFor r => z.1.n) callArgs
    (fun z => number (P z.1 z.2.1 z.2.2))

end PolylogExtractors.Directions

namespace PolylogExtractors.Directions
open Module

/-- The two containment properties used to find one row for both sources. -/
@[expose] def CoversPairs {n m l : ℕ} (k : ℕ) (M : Fin l → Lin n m) : Prop :=
  ∃ r : ℕ, ∃ P : Fin r → Lin n m, DirectionList k P ∧
    (∀ i, ∃ a, M a = P i) ∧ (∀ i j, i < j → ∃ a, M a = P i + P j)

/-- All size and program clauses of the original lemma remain available. -/
@[expose] def PairDirections : Prop :=
  ∃ A C : ℕ, 1 ≤ A ∧ 1 ≤ C ∧ ∃ m L : DirectionCase A → ℕ,
    (∀ i, (∃ j : ℕ, m i = 4 * 3^j) ∧
      i.n * i.k^C ≤ m i * (2*i.n)^C ∧ 1 ≤ L i ∧ L i * i.k^C ≤ (2*i.n)^C) ∧
    Program (fun i : DirectionCase A => i.n) listArgs m ∧
    Program (fun i : DirectionCase A => i.n) listArgs L ∧
    ∃ M : (i : DirectionCase A) → Fin (L i) → Lin i.n (m i),
      (∀ i, CoversPairs i.k (M i)) ∧ Computed M

end PolylogExtractors.Directions

namespace PolylogExtractors
open Classical

namespace Strip
open Finset
variable {n m l r : ℕ}

/-- View a list of blocks as a single word. -/
@[expose] def pack (x : Fin r → Word l) : Word (r*l) :=
  fun i => x (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

/-- Recover each block. -/
@[expose] def unpack (x : Word (r*l)) (i : Fin r) : Word l :=
  fun t => x (finProdFinEquiv (i,t))

end Strip

end PolylogExtractors

namespace PolylogExtractors
open Classical

namespace Replace
open Finset
variable {X Y : Type} {μ : X → ℝ} {ν : Y → ℝ} {s : Finset X} {u : Finset Y}
  {b : Finset X × Finset Y} {t h ℓ k l m j N r : ℕ} {W : X → Y → Word t}
variable {I : Type} [Fintype I]

/-- Lay out a finite family of values with one ordering fixed throughout. -/
@[expose] def batch (f : I → Word l) :=
  Strip.pack fun i => f ((Fintype.equivFin I).symm i)

/-- Read a named coordinate. -/
@[expose] def block (i : I) (x : Word (Fintype.card I*l)) :=
  Strip.unpack x (Fintype.equivFin I i)

end Replace

end PolylogExtractors

namespace PolylogExtractors
open Classical

namespace Compression
open Finset
variable {m l j n k d r a p R t u v b : ℕ}
open Replace

/-- The distinguished argument has index none. -/
abbrev Marks (r : ℕ) := Option (Fin r)

/-- A tuple with one distinguished entry. -/
abbrev Bundle (r n : ℕ) := Marks r → Word n

/-- The prefixes which will serve as evaluation points. -/
@[expose] def prefixes (p : ℕ) (W : Bundle r l) : Bundle r p :=
  fun i => window p 0 (W i)

end Compression

end PolylogExtractors

namespace PolylogExtractors.Thick
open Classical
open Replace Compression

/-- Dimension of a tuple, using the same indexing as the seed. -/
abbrev width (r l : ℕ) := Fintype.card (Marks r) * l

/-- Projection onto the distinguished word of a tuple. -/
@[expose] def original (r l : ℕ) : Word (width r l) →ₗ[ZMod 2] Word l where
  toFun := Replace.block (none : Marks r)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end PolylogExtractors.Thick

namespace PolylogExtractors
open Classical Finset

namespace Comparison
open Compression Thick
variable {r l d p : ℕ} {X Y : Type}

/-- Weighted tests off the frequencies exceptional on the current row. -/
@[expose] def Excludes [Fintype X] [Fintype Y] {n : ℕ}
    (S : X → Finset (Word n)) (h : ℕ) (μ : X → Y → ℝ) (U : X → Y → Word n) :=
  ∀ ξ, ∀ u : X → ℝ, ∀ v : Y → ℝ, Weight u → Weight v →
    |∑ x, ∑ y, if ξ ∈ S x then 0 else
      μ x y * u x * v y * phase ξ (U x y)| ≤ 1/(2:ℝ)^h

/-- Even after adding J exceptions, no nonzero sum can be localized
entirely in the distinguished word. Zero is available for padding. -/
@[expose] def Gap (r l J : ℕ) (S : Finset (Word (width r l))) :=
  0 ∈ S ∧ ∀ ξ : Fin J → Word (width r l), (∀ i, ξ i ∈ S) → ∀ v,
    ∑ i, ξ i = Flat.transpose (original r l) v → v = 0

/-- The two halves of the advice are the prefix and the sum of the
two local answers to the query specified by this prefix. -/
@[expose] def named (F : X → Bundle r l) (A B : X → Marks r → Word p → Word p)
    (x : X) (i : Marks r) : Word (p+p) :=
  let t := prefixes p (F x) i
  Fin.append t (A x i t + B x i t)

/-- Weighted comparison on distinct advice under the stated frequency restrictions. -/
@[expose] def Controls (r l p d h J : ℕ) (C : Word l → Word (p+p) → Word d) : Prop :=
  ∀ (X Y : Type) [Fintype X] [Fintype Y]
    (μ ν : X → Y → ℝ) (U : X → Y → Bundle r l) (S : X → Finset (Word (width r l))),
    (∀ x y, |ν x y| ≤ μ x y) → (∑ x, ∑ y, μ x y) ≤ 1 →
    Excludes S h μ (fun x y => Replace.batch (U x y)) →
    Excludes S h ν (fun x y => Replace.batch (U x y)) →
    (∀ x y, 0 < μ x y → Gap r l J (S x)) →
    ∀ (A : X → Marks r → Word p → Word p) (B : Y → Marks r → Word p → Word p)
      (f : Y → Word d → (Fin r → Word d) → ℝ),
      (∀ y a b, |f y a b| ≤ 1) → (∀ y b, ∑ a, f y a b = 0) →
      let D := named (fun z : X × Y => U z.1 z.2) (fun z => A z.1) (fun z => B z.2)
      let G := fun x y i => C (U x y i) (D (x,y) i)
      |∑ x, ∑ y, if ∀ i, D (x,y) (some i) ≠ D (x,y) none
        then ν x y * f y (G x y none) (fun i => G x y (some i)) else 0| ≤
          (∑ x, ∑ y, μ x y)/(2:ℝ)^(100*p) + 1/(2:ℝ)^((h:ℝ)/3)

/-- Admissible advice requests with at most the input length many slots. -/
abbrev Cases := {a : AdviceRequest // a.T ≤ a.n}

end Comparison

/-- Lemma 5.1. One algorithm handles every allowed number of rivals. -/
@[expose] def WeightedAdvice : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∃ l h J : Comparison.Cases → ℕ,
    (∀ i, let a := i.val
          let cost := C*a.T*(a.T.sqrt+1)
          a.p ≤ l i ∧ l i ≤ cost*a.p ∧ 100*a.T*a.p ≤ h i ∧ h i ≤ cost*a.p ∧
          1 ≤ J i ∧ J i ≤ cost) ∧
    Program (fun i : Comparison.Cases => i.val.T+i.val.p)
      (fun i => registers i.val.args) l ∧
    ∃ G : (i : Comparison.Cases) → Word (l i) → Word (i.val.p+i.val.p) → Word i.val.d,
      (∀ i, ∀ r : ℕ, r+1 ≤ i.val.T →
        Comparison.Controls r (l i) i.val.p i.val.d (h i) (J i) (G i)) ∧
      Program (fun z : (i : Comparison.Cases) × Word (l i) × Word (i.val.p+i.val.p) =>
          z.1.val.T + z.1.val.p)
        (fun z => registers (z.1.val.args ++ [number z.2.1, number z.2.2]))
        (fun z => number (G z.1 z.2.1 z.2.2))

end PolylogExtractors

namespace PolylogExtractors.Paper
open Classical Finset

/-- The short seed with signs and changes. -/
@[expose] def seed : Prop :=
  ∃ A, 1 ≤ A ∧ JointSeed A

/-- Two strong seeded extractors, each linear in the source at every seed. -/
@[expose] def reads : Prop :=
  StaggeredReads

/-- Advice that preserves a bounded weight. -/
@[expose] def advice : Prop :=
  WeightedAdvice

/-- The bound for two slopes. -/
@[expose] def separation : Prop :=
  SlopeSeparation

/-- Bounding intersections with a transformed graph. -/
@[expose] def alignment : Prop :=
  GraphAlignment

/-- Tagged products for distinct tags or repeated tags satisfying the address condition. -/
@[expose] def tags : Prop :=
  MaskTaggedProducts

/-- A projection selector with simultaneous guarantees. -/
@[expose] def selector : Prop :=
  JointProjectionSelector

/-- Dimension expansion over every field. -/
@[expose] def expansion : Prop :=
  Grid.DimensionExpansion

/-- An explicit list of directions and its extension to pairs. -/
@[expose] def directions : Prop :=
  LinearDirections ∧ Directions.PairDirections

end PolylogExtractors.Paper

namespace PolylogExtractors.Verified

/-- Theorem 2.1 (`thm:seed`). One short seed handles all the prescribed signs and changes. -/
theorem seed : Paper.seed := by sorry

/-- Lemma 3.1 (`lem:shortreads`). A short seed covers small requests. A longer seed gives nearly all
the entropy. -/
theorem reads : Paper.reads := by sorry

/-- Lemma 5.1 (`lem:advice`). The advice comparison controls centered tests even with a signed
weight. -/
theorem advice : Paper.advice := by sorry

/-- Lemma 5.2 (`semilinear`). A fixed semilinear change gives at most 9Q⁶ matches between distinct
slope sets. -/
theorem separation : Paper.separation := by sorry

/-- Lemma 5.3 (`align`). Few slopes admit a large intersection with a transformed graph. -/
theorem alignment : Paper.alignment := by sorry

/-- §6 (`sec:tags`). Two uniform programs give cancellation for distinct tags and admissible
repeated tags. -/
theorem tags : Paper.tags := by sorry

/-- Theorem 7.1 (`sel`). One selector gives both event bounds and simultaneous approximations of low
rank. -/
theorem selector : Paper.selector := by sorry

/-- Lemma 8.1 (`lem:grid`). A constant list of partial permutations expands subspaces over every
field. -/
theorem expansion : Paper.expansion := by sorry

/-- Lemma 8.2 (`lem:directions`). A uniform list of linear maps gives a large image and extends to
pairwise sums. -/
theorem directions : Paper.directions := by sorry

end PolylogExtractors.Verified
