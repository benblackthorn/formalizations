/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Listing.Program.Reconstruction

/-!
# Instructions with fuel

`FuelM` is a computation with fuel: it returns an optional value and the fuel that
remains. `instr c f` charges `c` units before it evaluates `f`, and fails with zero fuel when
less than `c` remains. On it are built the words `Word b` of absolute value at most `2^b`, the
checked operation `checked`, the exact condensation quotient `quotient` at twelve units,
loops with a three-unit charge plus the body cost per step, arrays filled one cell at a
time, grids of at most `m` rows and `2m` columns read at five units per cell, and loads of
input entries.
-/

public section

namespace HadamardCount.Listing
namespace Elimination

/-- Computation bounded by a fuel count, returning an optional value and remaining fuel. -/
structure FuelM (α : Type) where
  /-- Execute with `gas` units of fuel, returning an optional value and remaining fuel at most
  `gas`. -/
  run (gas : ℕ) : Option α × Fin (gas+1)

/-- Return `a` without spending any fuel. -/
@[expose] def FuelM.pure {α : Type} (a : α) : FuelM α := ⟨fun g => (some a, Fin.last g)⟩
/-- The fuel left after two actions in sequence is at most the original fuel. -/
theorem FuelM.bindFuel_lt {g : ℕ} (first : Fin (g + 1)) (second : Fin (first.val + 1)) :
    second.val < g + 1 :=
  Nat.lt_of_lt_of_le second.isLt first.isLt

/-- Sequence two fuel computations, threading remaining fuel and stopping on failure. -/
@[expose] def FuelM.bind {α β : Type} (a : FuelM α) (f : α → FuelM β) : FuelM β :=
  ⟨fun g =>
    let r := a.run g
    match r.1 with
    | none => (none,r.2)
    | some x =>
      let first := r.2
      let t := (f x).run first
      let second := t.2
      (t.1, ⟨second.val, FuelM.bindFuel_lt first second⟩)⟩

end Elimination

/-- `Monad` instance for `Elimination.FuelM`. -/
scoped instance : Monad Elimination.FuelM where
  pure := Elimination.FuelM.pure
  bind := Elimination.FuelM.bind

namespace Elimination

/-- Charge `cost` units, then evaluate `f`; with less than `cost` units left, fail with zero
fuel without evaluating `f`. -/
@[expose] def instr {α : Type} (cost : ℕ) (f : Unit → Option α) : FuelM α :=
  ⟨fun g => if cost ≤ g then (f (), ⟨g - cost, Nat.sub_lt_succ g cost⟩) else (none, 0)⟩
/-- Spend one unit of fuel and fail (`none`). -/
@[expose] def fail {α : Type} : FuelM α := instr 1 (fun _ => none)

/-- Signed integer with absolute value at most `2^b`. -/
abbrev Word (b : ℕ) := {z : ℤ // z.natAbs ≤ 2^b}
/-- The zero `b`-bit word. -/
@[expose] def Word.zero (b : ℕ) : Word b := ⟨0,by simp⟩
/-- The `b`-bit word representing `1`. -/
@[expose] def Word.one (b : ℕ) : Word b := ⟨1,Nat.one_le_pow _ _ (by decide)⟩

/-- Charge `cost + 2` units and compute `f ()`; the two extra units compare the result with
`2^b` and store it. A result of absolute value above `2^b` fails. -/
@[expose] def checked (b cost : ℕ) (f : Unit → ℤ) : FuelM (Word b) :=
  instr (cost+2) fun _ =>
    let z := f ()
    if h : z.natAbs ≤ 2^b then some ⟨z,h⟩ else none

/-- A fraction-free update with exact division. A zero divisor, nonzero
remainder, or an out-of-range quotient returns failure. -/
@[expose] def quotient {b : ℕ} (p x a c d : Word b) : FuelM (Word b) :=
  instr 12 fun _ =>
    let z := p.val*x.val-a.val*c.val
    if d.val=0 ∨ z % d.val≠0 then none else
      let y := z/d.val
      if h : y.natAbs ≤ 2^b then some ⟨y,h⟩ else none

theorem quotient_scratch_bound {b : ℕ} (p x a c : Word b) :
    (p.val*x.val-a.val*c.val).natAbs ≤ 2*(2^b)^2 := by
  have h1 := Int.natAbs_add_le (p.val*x.val) (-(a.val*c.val))
  rw [← sub_eq_add_neg,Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_mul] at h1
  have h2 := Nat.mul_le_mul p.property x.property
  have h3 := Nat.mul_le_mul a.property c.property
  rw [pow_two]; omega

/-- A loop of up to `k` steps that carries the current state. Each step charges three
units before it runs the body, which has its own charge. A failure stops the loop. -/
@[expose] def loop {α : Type} (f : ℕ → α → FuelM α) (k : ℕ) (s : α) : FuelM α :=
  Nat.rec (pure s) (fun i previous => do
    let a ← previous
    let _ ← instr 3 (fun _ => some ())
    f i a) k

/-- An array of `k` values computed one per index. Appending at index `i` is charged `i + 4`
units, the cost of copying the array, even when the array is updated in place. -/
@[expose] def fill {α : Type} (f : ℕ → FuelM α) (k : ℕ) : FuelM (Vector α k) :=
  Nat.rec (motive := fun i => FuelM (Vector α i)) (pure #v[]) (fun i previous => do
    let v ← previous
    let a ← f i
    instr (i + 4) (fun _ => some (v.push a))) k

/-- Dense matrix of `b`-bit words with at most `m` rows and at most `2 * m` columns. -/
structure Grid (m b : ℕ) where
  /-- Number of rows in the grid. -/
  rows : ℕ
  /-- Number of columns in the grid. -/
  cols : ℕ
  rowBound : rows ≤ m
  colBound : cols ≤ 2*m
  /-- Row-major vector storing the `rows * cols` words of the grid. -/
  words : Vector (Word b) (rows*cols)

/-- Build an `r × c` grid of `b`-bit words in `FuelM`, failing if `r > m` or `c > 2 * m`. -/
@[expose] def grid {m b : ℕ} (r c : ℕ) (f : ℕ → ℕ → FuelM (Word b)) : FuelM (Grid m b) := do
  let h ← instr 3 (fun _ => if h : r≤m ∧ c≤2*m then some (PLift.up h) else none)
  let a ← fill (fun k => do
    let ij ← instr 3 (fun _ => some (k/c,k%c))
    f ij.1 ij.2) (r*c)
  pure ⟨r,c,h.down.1,h.down.2,a⟩

/-- A computed dense offset and one indexed read; every bad index fails. -/
@[expose] def Grid.read {m b : ℕ} (A : Grid m b) (i j : ℕ) : FuelM (Word b) :=
  instr 5 fun _ =>
    if h : i<A.rows ∧ j<A.cols ∧ i*A.cols+j < A.rows*A.cols then
      some (A.words.get ⟨i*A.cols+j,h.2.2⟩) else none

theorem Grid.cells {m b : ℕ} (A : Grid m b) : A.words.toArray.size ≤ 2*m*m := by
  rw [A.words.size_toArray]
  have h := Nat.mul_le_mul A.rowBound A.colBound
  nlinarith

/-- Load entry `(i, j)` of `G` as a `b`-bit word in `FuelM`, failing on bad indices or
overflow. -/
@[expose] def inputWord {m b : ℕ} (G : ZMat m m) (i j : ℕ) : FuelM (Word b) :=
  if hi : i<m then if hj : j<m then checked b 3 (fun _ => G ⟨i,hi⟩ ⟨j,
    hj⟩) else fail else fail

/-- Read the `a`-th entry of `rows` in `FuelM` for two units of fuel, failing if out of
bounds. -/
@[expose] def getRow {m : ℕ} (rows : Array (Fin m)) (a : ℕ) : FuelM (Fin m) :=
  instr 2 (fun _ => rows[a]?)

end Elimination
end HadamardCount.Listing
