/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# Statement of Theorem 5.1: listing every realization on the machine of Section 5

The machine of Section 5 and the statement of Theorem 5.1.

The machine (namespace `Listing.Machine`): a program is a list of `Instruction`s; a
configuration `Config` holds the next instruction number, memory, written cells and
output records. `step` runs one instruction, and `configAt` gives the configuration
after the first `k`. `Instruction.ints` lists the integers an instruction involves.
`width` takes their largest bit length, and `cost` is `(w + 1)²`. `space` counts the
bits of the input cells and the memory cells written so far. A run halts at step `k` (`HaltsAt`)
when it reaches `halt` there with the current record empty; `time`, `peakSpace` and
`records` are its time, its space and its output.

The theorem (namespace `Listing`): an input is written in the array `inputArray`; a matrix
is output as the record `rowMajor`; `boundedRealizations D B H` is the set `𝒮(H)`,
`gramBits` is `b_G`, `boundBits` is `b_B`, `boundTerm` is `(b_B + 1)² [B < ∞]`,
`clippedBound` is `E` and `realizationMax` is `N_G`. Clauses (1) to (6) are
`ListsEachRealizationOnce`, `SpaceBound`, `PerRowCapTimeBound`, `FiniteAlphabetTimeBound`,
`TraceTimeBound` and `ExplicitTimeBound`, and `ListingTheorem` is Theorem 5.1: there are a
program and two polynomials in three variables with natural coefficients for which the
six clauses hold.
-/

public section

namespace HadamardCount

/-- Integer matrices with `m` rows and `n` columns. -/
abbrev ZMat (m n : ℕ) := Matrix (Fin m) (Fin n) ℤ

/-- The Gram matrix `A Aᵀ` of the rows of `A`. -/
@[expose]
def rowGram {m n : ℕ} (A : ZMat m n) : ZMat m m := A * A.transpose

/-- The set `𝒜(G; t, n)` of realizations of `G`: the `t × n` integer matrices `A` with
`A Aᵀ = G`. -/
@[expose]
def realizations (t n : ℕ) (G : ZMat t t) : Set (ZMat t n) := {A | rowGram A = G}

/-- The number `|𝒜(G; t, n)|` of realizations of `G`. -/
@[expose]
noncomputable def realizationCount (t n : ℕ) (G : ZMat t t) : ℕ := (realizations t n G).ncard

/-- The quantity `log max(1, a)`. -/
@[expose]
noncomputable def logCount (a : ℕ) : ℝ := Real.log (max 1 (a : ℝ))

/-- The per-row cap: `G i i ≤ K² n` for every `i`. -/
@[expose]
def PerRowCap {t : ℕ} (n : ℕ) (G : ZMat t t) (K : ℝ) : Prop :=
  ∀ i, (G i i : ℝ) ≤ K^2 * (n : ℝ)

/-- The trace cap: `0 ≤ tr G ≤ K² n²`. -/
@[expose]
def TraceCap {t : ℕ} (n : ℕ) (G : ZMat t t) (K : ℝ) : Prop :=
  0 ≤ Matrix.trace G ∧ ((Matrix.trace G : ℤ) : ℝ) ≤ K^2*(n:ℝ)^2

/-- A `t × n` integer matrix is a sign matrix if every entry is `1` or `-1`. -/
@[expose]
def IsSignMatrix (t n : ℕ) (M : Matrix (Fin t) (Fin n) ℤ) : Prop :=
  ∀ i j, M i j = 1 ∨ M i j = -1

/-- The sign realizations of `G`: realizations whose entries are all `1` or `-1`. -/
@[expose]
def signRealizations (t n : ℕ) (G : ZMat t t) : Set (ZMat t n) :=
  {A | rowGram A = G ∧ IsSignMatrix t n A}

end HadamardCount

public section

namespace HadamardCount.Listing

/-! ## Alphabets, entry bounds and the sets `𝒮(H)` -/

/-- The three alphabets of Theorem 5.1: `{-1, 1}`, `{-1, 0, 1}` and `ℤ`. -/
inductive Alphabet where
  | sign | ternary | integers

/-- The entries the alphabet allows. -/
@[expose]
def Alphabet.Allows : Alphabet → ℤ → Prop
  | .sign, z => z = 1 ∨ z = -1
  | .ternary, z => z = -1 ∨ z = 0 ∨ z = 1
  | .integers, _ => True

/-- The position `0`, `1` or `2` of the alphabet in the list `{-1, 1}`, `{-1, 0, 1}`, `ℤ`. -/
@[expose]
def Alphabet.position : Alphabet → ℤ
  | .sign => 0
  | .ternary => 1
  | .integers => 2

/-- `|z| ≤ B` for the entry bound `B`, where `none` stands for `B = ∞`. -/
@[expose]
def InEntryBound : Option ℕ → ℤ → Prop
  | none, _ => True
  | some b, z => -(b : ℤ) ≤ z ∧ z ≤ (b : ℤ)

/-- The set `𝒮(H)` of Theorem 5.1 for an `m × m` integer matrix `H`: the `m × n` integer
matrices `A` with `A Aᵀ = H` whose entries lie in the alphabet `D` and have absolute value
at most the entry bound `B`. -/
@[expose]
def boundedRealizations {m n : ℕ} (D : Alphabet) (B : Option ℕ) (G : ZMat m m) :
    Set (ZMat m n) :=
  {A | rowGram A = G ∧ ∀ i j, D.Allows (A i j) ∧ InEntryBound B (A i j)}

/-! ## The quantities `b_G`, `b_B`, `E` and `N_G` -/

/-- `max({0} ∪ {|G i j|})`, the largest absolute value of an entry of `G`, or `0`. -/
@[expose]
def maxEntry {m : ℕ} (G : ZMat m m) : ℕ :=
  Finset.univ.sup (fun i => Finset.univ.sup (fun j => (G i j).natAbs))

/-- `b_G = ⌈log₂(2 + max({0} ∪ {|G i j|}))⌉`. `Nat.clog 2 x` is the least `k` with
`x ≤ 2^k`. -/
@[expose]
def gramBits {m : ℕ} (G : ZMat m m) : ℕ := Nat.clog 2 (2+maxEntry G)

/-- `b_B = ⌈log₂(2 + B)⌉` for a finite entry bound `B`, and `0` for `B = ∞`. -/
@[expose]
def boundBits (B : Option ℕ) : ℕ := B.elim 0 (fun b => Nat.clog 2 (2+b))

/-- The term `(b_B + 1)² [B < ∞]` of clauses (3) to (6): `(b_B + 1)²` for a finite entry
bound and `0` for `B = ∞`. -/
@[expose]
def boundTerm (B : Option ℕ) : ℕ := if B.isSome then (boundBits B + 1) ^ 2 else 0

/-- `max({0} ∪ {G i i})`, the largest diagonal entry of `G`, or `0`. -/
@[expose]
def maxDiag {m : ℕ} (G : ZMat m m) : ℕ := Finset.univ.sup (fun i => (G i i).toNat)

/-- The least of `B` and `max({0} ∪ {G i i})`. -/
@[expose]
def clip {m : ℕ} (B : Option ℕ) (G : ZMat m m) : ℕ :=
  match B with | none => maxDiag G | some b => min (maxDiag G) b

/-- The clipped entry bound `E` of clause (6): the least of `B`, `max({0} ∪ {G i i})` and,
for the finite alphabets `{-1, 1}` and `{-1, 0, 1}`, `1`. -/
@[expose]
def clippedBound {m : ℕ} (D : Alphabet) (B : Option ℕ) (G : ZMat m m) : ℕ :=
  match D with
  | .integers => clip B G
  | .sign | .ternary => min 1 (clip B G)

/-- The number `N_G` of clause (6): the largest of the numbers `|𝒮(H)|`, where, for every
`0 ≤ j ≤ t` and every ordered choice of `j` distinct rows of `G` (an embedding
`Fin j ↪ Fin t`), `H` is the principal submatrix of `G` on these rows. -/
@[expose]
noncomputable def realizationMax {t : ℕ} (n : ℕ) (D : Alphabet) (B : Option ℕ)
    (G : ZMat t t) : ℕ :=
  (Finset.univ : Finset (Σ j : Fin (t + 1), Fin j ↪ Fin t)).sup fun x =>
    (boundedRealizations (n := n) D B (G.submatrix x.2 x.2)).ncard

end HadamardCount.Listing

/-! ## The machine -/

namespace HadamardCount.Listing.Machine

/-- An operand: an integer constant, or the input cell `I[a]` or the memory cell `M[a]` at a
constant address `a`. -/
inductive Operand where
  | const (z : ℤ)
  | input (a : ℕ)
  | memory (a : ℕ)

/-- An address: an integer constant plus the contents of at most two memory cells at
constant addresses. -/
structure Address where
  /-- Constant integer offset of the address. -/
  const : ℤ
  /-- Optional first memory cell whose contents are added to `const`. -/
  cell₁ : Option ℕ := none
  /-- Optional second memory cell whose contents are added to `const`. -/
  cell₂ : Option ℕ := none

/-- The operations `+`, `-`, `×`, `div` and `mod` of an instruction `x := y ∘ z`. -/
inductive ArithOp where
  | add | sub | mul | div | mod

/-- The comparisons `<`, `≤`, `=`, `≠`, `≥` and `>` of a conditional jump. -/
inductive Comparison where
  | lt | le | eq | ne | ge | gt

/-- The instructions. Here `x` is a memory cell at a constant address, `y` and `z` are
operands, `e` is an address and `ℓ` is an instruction number. -/
inductive Instruction where
  /-- `x := y`. -/
  | assign (x : ℕ) (y : Operand)
  /-- `x := y ∘ z`. -/
  | compute (o : ArithOp) (x : ℕ) (y z : Operand)
  /-- `x := I[e]`. -/
  | loadInput (x : ℕ) (e : Address)
  /-- `x := M[e]`. -/
  | load (x : ℕ) (e : Address)
  /-- `M[e] := y`. -/
  | store (e : Address) (y : Operand)
  /-- `if y ρ z goto ℓ`. -/
  | jumpIf (ρ : Comparison) (y z : Operand) (ℓ : ℕ)
  /-- `goto ℓ`. -/
  | jump (ℓ : ℕ)
  /-- Append `y` to the current output record. -/
  | append (y : Operand)
  /-- End the current record and start an empty one. -/
  | endRecord
  /-- `halt`. -/
  | halt

/-- A program: a finite list of instructions, numbered from `0`. -/
abbrev Program := List Instruction

/-- A configuration of a run: the number of the instruction to run next, the memory, the
memory cells written so far, the finished output records in the order written, and the
current record. -/
structure Config where
  /-- Index of the next instruction to execute. -/
  pc : ℕ
  /-- Current integer memory state indexed by address. -/
  mem : ℕ → ℤ
  /-- Finite set of memory addresses written during the run so far. -/
  written : Finset ℕ
  /-- Completed output records in emission order. -/
  records : List (List ℤ)
  /-- Entries emitted into the current unfinished output record. -/
  current : List ℤ

/-- The configuration at the start: instruction `0` runs next, every memory cell holds `0`
and none is written, and no record is output; the current record is empty. -/
@[expose]
def Config.init : Config := ⟨0, fun _ => 0, ∅, [], []⟩

/-- The value of an operand. -/
@[expose]
def Operand.val (I M : ℕ → ℤ) : Operand → ℤ
  | .const z => z
  | .input a => I a
  | .memory a => M a

/-- The integers an operand involves: the constant it names, or the constant address it
names and the contents of the cell it reads. -/
@[expose]
def Operand.ints (I M : ℕ → ℤ) : Operand → List ℤ
  | .const z => [z]
  | .input a => [(a : ℤ), I a]
  | .memory a => [(a : ℤ), M a]

/-- The value of an address: its constant plus the contents of its cells. -/
@[expose]
def Address.val (M : ℕ → ℤ) (e : Address) : ℤ :=
  e.const + e.cell₁.elim 0 M + e.cell₂.elim 0 M

/-- The integers an address involves besides its value: its constant, and the constant
address and the contents of each of its cells. -/
@[expose]
def Address.ints (M : ℕ → ℤ) (e : Address) : List ℤ :=
  e.const :: (e.cell₁.elim [] fun r => [(r : ℤ), M r]) ++
    (e.cell₂.elim [] fun r => [(r : ℤ), M r])

/-- The result of `a ∘ b`, if it is defined. `div` and `mod` are Lean's `/` and `%` on `ℤ`
(`Int.ediv` and `Int.emod`), the quotient and the remainder of Euclidean division, and are
undefined for the divisor `0`. -/
@[expose]
def ArithOp.apply : ArithOp → ℤ → ℤ → Option ℤ
  | .add, a, b => some (a + b)
  | .sub, a, b => some (a - b)
  | .mul, a, b => some (a * b)
  | .div, a, b => if b = 0 then none else some (a / b)
  | .mod, a, b => if b = 0 then none else some (a % b)

/-- Whether `a ρ b` holds. -/
@[expose]
def Comparison.holds : Comparison → ℤ → ℤ → Bool
  | .lt, a, b => decide (a < b)
  | .le, a, b => decide (a ≤ b)
  | .eq, a, b => decide (a = b)
  | .ne, a, b => decide (a ≠ b)
  | .ge, a, b => decide (a ≥ b)
  | .gt, a, b => decide (a > b)

/-- Write `v` into the memory cell `a`, and record that the cell has been written. -/
@[expose]
def Config.write (c : Config) (a : ℕ) (v : ℤ) : Config :=
  { c with mem := Function.update c.mem a v, written := insert a c.written }

/-- Run an instruction at `c` with input array `I`. The run stops at `halt`, at a
negative address or at a zero divisor. Otherwise, execution proceeds to the next
instruction or follows a jump. -/
@[expose]
def Instruction.exec (I : ℕ → ℤ) (c : Config) : Instruction → Option Config
  | .assign x y => some { c.write x (y.val I c.mem) with pc := c.pc + 1 }
  | .compute o x y z =>
      (o.apply (y.val I c.mem) (z.val I c.mem)).map fun v => { c.write x v with pc := c.pc + 1 }
  | .loadInput x e =>
      if 0 ≤ e.val c.mem then some { c.write x (I (e.val c.mem).toNat) with pc := c.pc + 1 }
      else none
  | .load x e =>
      if 0 ≤ e.val c.mem then some { c.write x (c.mem (e.val c.mem).toNat) with pc := c.pc + 1 }
      else none
  | .store e y =>
      if 0 ≤ e.val c.mem then
        some { c.write (e.val c.mem).toNat (y.val I c.mem) with pc := c.pc + 1 }
      else none
  | .jumpIf ρ y z ℓ =>
      some { c with pc := if ρ.holds (y.val I c.mem) (z.val I c.mem) then ℓ else c.pc + 1 }
  | .jump ℓ => some { c with pc := ℓ }
  | .append y => some { c with pc := c.pc + 1, current := c.current ++ [y.val I c.mem] }
  | .endRecord => some { c with pc := c.pc + 1, records := c.records ++ [c.current], current := [] }
  | .halt => none

/-- Run instruction `c.pc` of `P` on the input array `I`. The run also stops when
`c.pc` is past the last instruction. -/
@[expose]
def step (P : Program) (I : ℕ → ℤ) (c : Config) : Option Config :=
  match P[c.pc]? with
  | none => none
  | some i => i.exec I c

/-- The integers the instruction involves at the memory `M`: the constants and constant
addresses it names, the contents of the cells it reads, the address it forms, the value it
computes or writes, and its jump target. -/
@[expose]
def Instruction.ints (I M : ℕ → ℤ) : Instruction → List ℤ
  | .assign x y => (x : ℤ) :: y.ints I M
  | .compute o x y z =>
      (x : ℤ) :: y.ints I M ++ z.ints I M ++ (o.apply (y.val I M) (z.val I M)).toList
  | .loadInput x e =>
      (x : ℤ) :: e.ints M ++ [e.val M] ++ (if 0 ≤ e.val M then [I (e.val M).toNat] else [])
  | .load x e =>
      (x : ℤ) :: e.ints M ++ [e.val M] ++ (if 0 ≤ e.val M then [M (e.val M).toNat] else [])
  | .store e y => e.ints M ++ [e.val M] ++ y.ints I M
  | .jumpIf _ y z ℓ => y.ints I M ++ z.ints I M ++ [(ℓ : ℤ)]
  | .jump ℓ => [(ℓ : ℤ)]
  | .append y => y.ints I M
  | .endRecord => []
  | .halt => []

/-- The least `w ≥ 0` with `|z| < 2^w`. -/
@[expose]
def bits (z : ℤ) : ℕ := z.natAbs.size

/-- The number of bits taken by a cell holding `z`. -/
@[expose]
def cellBits (z : ℤ) : ℕ := bits z + 1

/-- The width of the instruction to run at `c`: the least `w ≥ 0` with `|z| < 2^w` for every
integer `z` it involves, so the largest `bits z`, and `0` when it involves none. -/
@[expose]
def width (P : Program) (I : ℕ → ℤ) (c : Config) : ℕ :=
  match P[c.pc]? with
  | none => 0
  | some i => ((i.ints I c.mem).map bits).foldr max 0

/-- The cost of the instruction to run at `c`: `(w + 1)²` bit operations for its width
`w`. -/
@[expose]
def cost (P : Program) (I : ℕ → ℤ) (c : Config) : ℕ := (width P I c + 1) ^ 2

/-- The bits taken at the configuration `c` by the first `size` cells of the input array
and the memory cells written so far, a cell holding `z` taking `bits z + 1` bits. -/
@[expose]
def space (I : ℕ → ℤ) (size : ℕ) (c : Config) : ℕ :=
  ∑ a ∈ Finset.range size, cellBits (I a) + ∑ a ∈ c.written, cellBits (c.mem a)

/-- One step, or no change once the run has stopped. -/
@[expose]
def next (P : Program) (I : ℕ → ℤ) (c : Config) : Config := (step P I c).getD c

/-- The configuration after `k` steps from the start. -/
@[expose]
def configAt (P : Program) (I : ℕ → ℤ) (k : ℕ) : Config := (next P I)^[k] Config.init

/-- The run of `P` on `I` halts at step `k` when all earlier steps are defined
and it executes `halt` at step `k` with an empty current record. -/
@[expose]
def HaltsAt (P : Program) (I : ℕ → ℤ) (k : ℕ) : Prop :=
  (∀ j < k, step P I (configAt P I j) ≠ none) ∧ P[(configAt P I k).pc]? = some .halt ∧
    (configAt P I k).current = []

/-- The total cost of the instructions at steps `0` to `k`; for a run that halts at step
`k`, its time, `halt` included. -/
@[expose]
def time (P : Program) (I : ℕ → ℤ) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (k + 1), cost P I (configAt P I j)

/-- The largest number of bits taken at one of the steps `0` to `k` by the first `size`
input cells and the memory cells written so far; for a run that halts at step `k`, its
space. -/
@[expose]
def peakSpace (P : Program) (I : ℕ → ℤ) (size k : ℕ) : ℕ :=
  (Finset.range (k + 1)).sup fun j => space I size (configAt P I j)

/-- The records output by step `k`. -/
@[expose]
def records (P : Program) (I : ℕ → ℤ) (k : ℕ) : List (List ℤ) := (configAt P I k).records

end HadamardCount.Listing.Machine

/-! ## Theorem 5.1 -/

namespace HadamardCount.Listing

open Machine

/-- The input array holds `t`, `n`, the position of `D` and the bound `B` (`-1` for infinity).
It then holds `G` row by row, with `G i j` in cell `4 + t * i + j`, followed by zeros. -/
@[expose]
def inputArray {t : ℕ} (n : ℕ) (D : Alphabet) (B : Option ℕ) (G : ZMat t t) (a : ℕ) : ℤ :=
  if a = 0 then t
  else if a = 1 then n
  else if a = 2 then D.position
  else if a = 3 then B.elim (-1) fun b => (b : ℤ)
  else if h : a - 4 < t * t then
    let ij := finProdFinEquiv.symm (⟨a - 4, h⟩ : Fin (t * t))
    G ij.1 ij.2
  else 0

/-- The number `t² + 4` of the input cells. -/
@[expose]
def inputSize (t : ℕ) : ℕ := t * t + 4

/-- A matrix as an output record: its entries row by row. -/
@[expose]
def rowMajor {t n : ℕ} (A : ZMat t n) : List ℤ :=
  (List.finRange t).flatMap fun i => List.ofFn (A i)

/-- Clause (1): on every input the program halts and outputs each element of `𝒮(G)` exactly
once, and nothing else. -/
@[expose]
def ListsEachRealizationOnce (R : Program) : Prop :=
  ∀ (t n : ℕ) (G : ZMat t t) (D : Alphabet) (B : Option ℕ),
    ∃ k, HaltsAt R (inputArray n D B G) k ∧ (records R (inputArray n D B G) k).Nodup ∧
      ∀ r, r ∈ records R (inputArray n D B G) k ↔
        ∃ A : ZMat t n, A ∈ boundedRealizations D B G ∧ r = rowMajor A

/-- Clause (2): on every input the space is at most `P_space(t, n, b_G) + b_B` bits. -/
@[expose]
def SpaceBound (R : Program) (P : MvPolynomial (Fin 3) ℕ) : Prop :=
  ∀ (t n : ℕ) (G : ZMat t t) (D : Alphabet) (B : Option ℕ) (k : ℕ),
    HaltsAt R (inputArray n D B G) k →
      peakSpace R (inputArray n D B G) (inputSize t) k ≤
        MvPolynomial.eval ![t, n, gramBits G] P + boundBits B

/-- Clause (3): for every `K ≥ 1` there is a constant `C_K` such that, on every input with
`G i i ≤ K² n` for every `i`, the time is at most
`exp(C_K n² / log(3 + n)) P_time(t, n, b_G) + (b_B + 1)² [B < ∞]` bit operations. -/
@[expose]
def PerRowCapTimeBound (R : Program) (P : MvPolynomial (Fin 3) ℕ) : Prop :=
  ∀ K : ℝ, 1 ≤ K → ∃ C : ℝ,
    ∀ (t n : ℕ) (G : ZMat t t) (D : Alphabet) (B : Option ℕ), PerRowCap n G K →
      ∀ k, HaltsAt R (inputArray n D B G) k →
        (time R (inputArray n D B G) k : ℝ) ≤
          Real.exp (C * (n : ℝ) ^ 2 / Real.log (3 + (n : ℝ))) *
            ((MvPolynomial.eval ![t, n, gramBits G] P : ℕ) : ℝ) + (boundTerm B : ℝ)

/-- Clause (4): there is an absolute constant `C` such that, on every input with
`D = {-1, 1}` or `D = {-1, 0, 1}`, the time is at most
`exp(C n² / log(3 + n)) P_time(t, n, b_G) + (b_B + 1)² [B < ∞]` bit operations. -/
@[expose]
def FiniteAlphabetTimeBound (R : Program) (P : MvPolynomial (Fin 3) ℕ) : Prop :=
  ∃ C : ℝ, ∀ (t n : ℕ) (G : ZMat t t) (D : Alphabet) (B : Option ℕ),
    (D = .sign ∨ D = .ternary) →
      ∀ k, HaltsAt R (inputArray n D B G) k →
        (time R (inputArray n D B G) k : ℝ) ≤
          Real.exp (C * (n : ℝ) ^ 2 / Real.log (3 + (n : ℝ))) *
            ((MvPolynomial.eval ![t, n, gramBits G] P : ℕ) : ℝ) + (boundTerm B : ℝ)

/-- Clause (5): for every `K ≥ 1` there is a constant `C'_K` such that, on every input with
`tr G ≤ K² n²`, the time is at most
`exp(C'_K n² (log log(3 + n))² / log(3 + n)) P_time(t, n, b_G) + (b_B + 1)² [B < ∞]` bit
operations. -/
@[expose]
def TraceTimeBound (R : Program) (P : MvPolynomial (Fin 3) ℕ) : Prop :=
  ∀ K : ℝ, 1 ≤ K → ∃ C : ℝ,
    ∀ (t n : ℕ) (G : ZMat t t) (D : Alphabet) (B : Option ℕ),
      ((Matrix.trace G : ℤ) : ℝ) ≤ K ^ 2 * (n : ℝ) ^ 2 →
        ∀ k, HaltsAt R (inputArray n D B G) k →
          (time R (inputArray n D B G) k : ℝ) ≤
            Real.exp (C * ((n : ℝ) ^ 2 * Real.log (Real.log (3 + (n : ℝ))) ^ 2 /
              Real.log (3 + (n : ℝ)))) *
              ((MvPolynomial.eval ![t, n, gramBits G] P : ℕ) : ℝ) + (boundTerm B : ℝ)

/-- Clause (6): on every input the time is at most
`(2E + 1)ⁿ N_G P_time(t, n, b_G) + (b_B + 1)² [B < ∞]` bit operations. -/
@[expose]
def ExplicitTimeBound (R : Program) (P : MvPolynomial (Fin 3) ℕ) : Prop :=
  ∀ (t n : ℕ) (G : ZMat t t) (D : Alphabet) (B : Option ℕ) (k : ℕ),
    HaltsAt R (inputArray n D B G) k →
      time R (inputArray n D B G) k ≤
        (2 * clippedBound D B G + 1) ^ n * realizationMax n D B G *
          MvPolynomial.eval ![t, n, gramBits G] P + boundTerm B

/-- **Theorem 5.1.** There are a program for the machine and polynomials `P_time` and
`P_space` in three variables with natural coefficients such that clauses (1) to (6) hold. -/
@[expose]
def ListingTheorem : Prop :=
  ∃ (R : Program) (Ptime Pspace : MvPolynomial (Fin 3) ℕ),
    ListsEachRealizationOnce R ∧ SpaceBound R Pspace ∧ PerRowCapTimeBound R Ptime ∧
      FiniteAlphabetTimeBound R Ptime ∧ TraceTimeBound R Ptime ∧ ExplicitTimeBound R Ptime

end HadamardCount.Listing

/-- Theorem 5.1 on the random-access machine. -/
theorem HadamardCount.Listing.Machine.listing_theorem : HadamardCount.Listing.ListingTheorem := by
  sorry
