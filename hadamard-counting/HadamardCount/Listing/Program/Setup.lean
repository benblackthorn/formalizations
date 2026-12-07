/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Listing.Meter.MeterWidth
public import HadamardCount.Listing.Program.PlanCheck
public import HadamardCount.Listing.Meter.SizePolynomial

/-!
# The setup

`prepare` is the setup of the listing program. It scans the dense input row by row for
the largest absolute entry. The diagonal scan finds the maximum of zero and the diagonal
entries, and records whether all diagonal entries are nonnegative. The setup compares a
finite entry bound once with this maximum to form the clipped entry bound `E`. It computes
the radix power `(2E+1)^n` by repeated multiplication. Each word instruction is charged
`(W+1)^2` bit operations at the width
`W = wordBits m n (gramBits G)`, and reading a finite entry bound is charged
`4 (boundBits B + 1)^2`; the space is `(20 + m^2 + 2m + n)(W+1) + boundBits B` bits.
`prepare_nonneg`, `prepare_maxEntry`, `prepare_maxDiag` and `prepare_radius` state
the values of the setup. `spent_le` and `space_le` bound its time and space.
-/

public section


namespace HadamardCount.Listing.Setup
open Instructions

/-- The state of a setup loop: the value so far, a flag, and the word instructions charged. -/
structure CellRun where
  /-- Numeric value accumulated so far by the loop. -/
  value : ℕ
  /-- Boolean flag accumulated so far by the loop. -/
  ok : Bool
  /-- Word instructions charged so far by the loop. -/
  ops : ℕ

/-- Initial `CellRun` state with value `0`, flag `true`, and `0` operations. -/
@[expose] def empty : CellRun := ⟨0,true,0⟩

/-- Combine two loop states: the larger value, the conjunction of the flags, and the
instructions of both plus four for the comparison, the flag, the cursor step and the
branch. -/
@[expose] def merge (a b : CellRun) : CellRun :=
  ⟨max a.value b.value, a.ok && b.ok, a.ops+b.ops+4⟩

/-- A loop over `k` cursor positions that merges the state at each position into the running
state. Each position is evaluated once, and no array of positions is built. -/
@[expose] def collect (k : ℕ) (f : ℕ → CellRun) (a : CellRun) : CellRun :=
  scan (fun i s => merge s (f i)) k a

private theorem collect_le (k : ℕ) (f : ℕ → CellRun) (a : CellRun) (L : ℕ) :
    (collect k f a).value ≤ L ↔ a.value ≤ L ∧ ∀ i < k, (f i).value ≤ L := by
  induction k generalizing a with
  | zero => simp [collect,scan]
  | succ k ih =>
    change (collect k f (merge a (f k))).value ≤ L ↔ _
    rw [ih, Nat.forall_lt_succ_right]
    simp only [merge,max_le_iff]; tauto

private theorem collect_ok (k : ℕ) (f : ℕ → CellRun) (a : CellRun) :
    (collect k f a).ok = true ↔ a.ok = true ∧ ∀ i < k, (f i).ok = true := by
  induction k generalizing a with
  | zero => simp [collect,scan]
  | succ k ih =>
    change (collect k f (merge a (f k))).ok = true ↔ _
    rw [ih,Nat.forall_lt_succ_right]
    simp only [merge,Bool.and_eq_true]; tauto

/-- The operations of the collection are the initial operations and four per item plus its cost. -/
theorem collect_ops (k : ℕ) (f : ℕ → CellRun) (a : CellRun) (c : ℕ)
    (hc : ∀ i, (f i).ops = c) : (collect k f a).ops = a.ops+k*(c+4) := by
  induction k generalizing a with
  | zero => simp [collect,scan]
  | succ k ih =>
    change (collect k f (merge a (f k))).ops = _
    rw [ih]; simp only [merge,hc,Nat.succ_mul]; omega

/-- The entry `(i, j)` of the dense input, and `0` outside the matrix. The setup reads only
entries inside the matrix; the default makes the function total. -/
@[expose] def cell {m : ℕ} (G : ZMat m m) (i j : ℕ) : ℤ :=
  if hi : i < m then if hj : j < m then G ⟨i,hi⟩ ⟨j,hj⟩ else 0 else 0

@[simp] theorem cell_val {m : ℕ} (G : ZMat m m) (i j : Fin m) : cell G i.val j.val = G i j := by
  simp [cell,i.isLt,j.isLt]

/-- The scan of all entries for the largest absolute value, at six word instructions per
entry for the address, the guard, the load and the absolute value. -/
@[expose] def dense {m : ℕ} (G : ZMat m m) : CellRun :=
  collect m (fun i => collect m (fun j => ⟨(cell G i j).natAbs,true,6⟩) empty) empty

/-- The diagonal scan returns the maximum of zero and the diagonal entries and a flag
that is true if all diagonal entries are nonnegative. Each entry costs ten word
instructions, six for the entry operation and four to merge the loop state. -/
@[expose] def diagonal {m : ℕ} (G : ZMat m m) : CellRun :=
  collect m (fun i => let z := cell G i i; ⟨z.toNat, decide (0 ≤ z), 6⟩) empty

private theorem dense_value {m : ℕ} (G : ZMat m m) : (dense G).value = maxEntry G := by
  apply Nat.le_antisymm
  · simp only [dense,collect_le,empty,Nat.zero_le,true_and]
    intro i hi j hj
    exact (cell_val G ⟨i,hi⟩ ⟨j,hj⟩) ▸ entry_le G ⟨i,hi⟩ ⟨j,hj⟩
  · have h := (collect_le m _ empty (dense G).value).mp (show (dense G).value ≤ _ from le_rfl)
    apply Finset.sup_le; intro i _; apply Finset.sup_le; intro j _
    have r := (collect_le m _ empty (dense G).value).mp (h.2 i.val i.isLt)
    simpa only [cell_val] using r.2 j.val j.isLt

private theorem diagonal_value {m : ℕ} (G : ZMat m m) : (diagonal G).value = maxDiag G := by
  apply Nat.le_antisymm
  · simp only [diagonal,collect_le,empty,Nat.zero_le,true_and]
    intro i hi
    have h : (G ⟨i,hi⟩ ⟨i,hi⟩).toNat ≤ maxDiag G :=
      Finset.le_sup (f := fun i => (G i i).toNat) (Finset.mem_univ _)
    simpa [cell,hi] using h
  · have h := (collect_le m _ empty (diagonal G).value).mp (show (diagonal G).value ≤
      _ from le_rfl)
    apply Finset.sup_le; intro i _
    simpa only [cell_val] using h.2 i.val i.isLt

private theorem diagonal_ok {m : ℕ} (G : ZMat m m) : (diagonal G).ok = nonnegative G := by
  apply Bool.eq_iff_iff.mpr
  rw [nonnegative_iff]; simp only [diagonal,collect_ok,empty,true_and,decide_eq_true_eq]
  constructor
  · intro h i; simpa only [cell_val] using h i.val i.isLt
  · intro h i hi; simpa [cell,hi] using h ⟨i,hi⟩

private theorem dense_steps {m : ℕ} (G : ZMat m m) : (dense G).ops = m*(m*10+4) := by
  unfold dense; rw [collect_ops m _ empty (m*10)]; simp [empty]
  intro i; rw [collect_ops m _ empty 6]; simp [empty]
  intro _; rfl

private theorem diagonal_steps {m : ℕ} (G : ZMat m m) : (diagonal G).ops = m*10 := by
  unfold diagonal; rw [collect_ops m _ empty 6]; simp [empty]
  intro _; rfl

/-- The radix power by repeated multiplication, at four word instructions per step for the
multiplication, the move, the decrement and the branch. -/
@[expose] def power (r : ℕ) : ℕ → CellRun → CellRun
  | 0, s => s
  | k+1, s => power r k ⟨s.value*r, s.ok, s.ops+4⟩

theorem power_ops (r k : ℕ) (s : CellRun) : (power r k s).ops = s.ops+4*k := by
  induction k generalizing s with
  | zero => simp [power]
  | succ k ih => rw [power,ih]; dsimp only; omega

/-- Let `d` be the maximum of zero and the diagonal entries. The clipped bound is the
smaller of `B` and `d` for a finite entry bound `B`, and `d` when the bound is absent.
For signs and ternary entries, the bound is capped at `1`. It is at most `d` and fits
the word width. -/
@[expose] def clipRead (D : Alphabet) (B : Option ℕ) (d : ℕ) : ℕ :=
  let c := B.elim d (fun b => if b < d then b else d)
  Alphabet.casesOn D (min 1 c) (min 1 c) c

private theorem clipRead_eq {m : ℕ} (D : Alphabet) (B : Option ℕ) (G : ZMat m m) :
    clipRead D B (maxDiag G) = clippedBound D B G := by
  cases D <;> cases B <;> simp [clipRead,clippedBound,clip] <;> split <;> omega

/-- Output of `Setup.prepare`: diagonal sign flag, clipped bound, radix power, entry maxima,
and bit-time and bit-space charges. -/
structure Result where
  /-- Whether every diagonal entry of `G` is nonnegative. -/
  nonneg : Bool
  /-- Clipped entry bound `E = clippedBound D B G`. -/
  radius : ℕ
  /-- Radix power `(radix E)^n` counting candidate row codes. -/
  choices : ℕ
  /-- Maximum absolute value among all entries of `G`. -/
  maxEntry : ℕ
  /-- Maximum of `0` and all diagonal entries of `G`. -/
  maxDiag : ℕ
  /-- Total setup time charged in bit operations. -/
  spent : ℕ
  /-- Peak setup space charged in bits. -/
  space : ℕ

/-- The setup returns the diagonal flag, the clipped entry bound and the radix power
`(2E+1)^n`. It also returns the largest absolute entry and the maximum of zero and
the diagonal entries, with time in bit operations and space in bits.
Each word instruction costs `(W+1)^2` at width `W = wordBits m n (gramBits G)`, which
covers schoolbook multiplication of `W`-bit words. Comparing a finite entry bound with
the diagonal maximum adds `4 (boundBits B + 1)^2` once. The space counts the `m^2`
input words and `20 + 2m + n` working words at `W+1` bits each, and the
`boundBits B` bits of the entry bound. -/
@[expose] def prepare {m : ℕ} (n : ℕ) (D : Alphabet) (B : Option ℕ) (G : ZMat m m) : Result :=
  let g := dense G
  let d := diagonal G
  let e := clipRead D B d.value
  let q := power (radix e) n ⟨1,true,0⟩
  let b := Nat.clog 2 (2+g.value)
  let W := wordBits m n b
  let wide := B.elim 0 (fun _ => 4 * (boundBits B + 1) ^ 2)
  ⟨d.ok,e,q.value,g.value,d.value,
    (g.ops+d.ops+q.ops+20)*(W+1)^2+wide,
    (20+m*m+2*m+n)*(W+1)+boundBits B⟩

@[simp] theorem prepare_nonneg {m : ℕ} (n : ℕ) (D : Alphabet) (B : Option ℕ) (G : ZMat m m) :
    (prepare n D B G).nonneg = nonnegative G := diagonal_ok G
@[simp] theorem prepare_maxEntry {m : ℕ} (n : ℕ) (D : Alphabet) (B : Option ℕ)
    (G : ZMat m m) :
    (prepare n D B G).maxEntry = maxEntry G := dense_value G
@[simp] theorem prepare_maxDiag {m : ℕ} (n : ℕ) (D : Alphabet) (B : Option ℕ) (G : ZMat m m) :
    (prepare n D B G).maxDiag = maxDiag G := diagonal_value G
@[simp] theorem prepare_radius {m : ℕ} (n : ℕ) (D : Alphabet) (B : Option ℕ) (G : ZMat m m) :
    (prepare n D B G).radius = clippedBound D B G := by
  change clipRead D B (diagonal G).value = _; rw [diagonal_value,clipRead_eq]
/-- Polynomial bit-time bound for setup in `(m, n, b)`, excluding the entry-bound comparison
surcharge. -/
@[expose] def timePoly (m n b : ℕ) := (18*m*m+12*m+8*n+64)*(wordBits m n b+1)^2
/-- Polynomial bit-space bound for setup in `(m, n, b)`, excluding `boundBits B`. -/
@[expose] def spacePoly (m n b : ℕ) := (24+2*m*m+2*m+n)*(wordBits m n b+1)

theorem timePolynomial : Polynomial3 timePoly := by
  unfold timePoly wordBits coreWidth
  exact polynomial3_of_inst
theorem spacePolynomial : Polynomial3 spacePoly := by
  unfold spacePoly wordBits coreWidth
  exact polynomial3_of_inst

theorem spent_le {m : ℕ} (n : ℕ) (D : Alphabet) (B : Option ℕ) (G : ZMat m m) :
    (prepare n D B G).spent ≤ timePoly m n (gramBits G)+4*(boundBits B+1)^2 := by
  simp only [prepare,dense_steps,diagonal_steps,power_ops,dense_value,Nat.zero_add]
  change _ ≤ (18*m*m+12*m+8*n+64)*(wordBits m n (gramBits G)+1)^2+_
  apply Nat.add_le_add _ (by cases B <;> simp)
  apply Nat.mul_le_mul_right
  cases m with
  | zero => simp; omega
  | succ m => nlinarith

theorem space_le {m : ℕ} (n : ℕ) (D : Alphabet) (B : Option ℕ) (G : ZMat m m) :
    (prepare n D B G).space ≤ spacePoly m n (gramBits G)+boundBits B := by
  simp only [prepare,dense_value,spacePoly]
  apply Nat.add_le_add_right; apply Nat.mul_le_mul_right
  nlinarith

end HadamardCount.Listing.Setup
