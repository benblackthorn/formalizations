/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Listing.Program.ListingRealizations

/-!
# Word instructions of the prefix test

An expression `Expr m` computes an integer from the dense array of the Gram matrix, the
radix codes of the prefix rows and the sizes of the input: constants, the prefix length,
the radix `2E+1`, the clipped entry bound `E`, an entry of `G`, a row code, a binary
operation of `Op`, and the loops `sum` and `all`. Comparisons return `0` or `1`.
`Expr.eval` gives the value. `Expr.ops` gives the number of word instructions the meter
charges: three for an entry of `G` (address and load), `p + 2` for the code of a prefix row
read by a linear scan of a prefix of length `p`, and every loop iteration. `Expr.regs`
bounds the words held at one time: a loop holds its accumulator, index and bound beside
one evaluation of its body. `prefixTest` is the prefix test, and `prefixTest_correct` shows
that it evaluates to `1` exactly when `valid` holds.
-/

public section



namespace HadamardCount.Listing.Instructions

/-- Binary arithmetic, comparison, and Boolean operations of the expression language. -/
inductive Op where
| add | sub | mul | udiv | umod | sdiv | le | eq | conj | disj

/-- Indicator integer equal to `1` when `P` holds and `0` otherwise. -/
@[expose] def flag (P : Prop) [Decidable P] : ℤ := if P then 1 else 0

@[simp] theorem flag_eq_one {P : Prop} [Decidable P] : flag P = 1 ↔ P := by
  by_cases h : P <;> simp [flag,h]

/-- Evaluate a binary operation `Op` on two integer operands. -/
@[expose] def Op.act : Op → ℤ → ℤ → ℤ
| .add, a,b => a+b
| .sub, a,b => a-b
| .mul, a,b => a*b
| .sdiv, a,b => a / b
| .udiv, a,b => (a.toNat / b.toNat : ℕ)
| .umod, a,b => (a.toNat % b.toNat : ℕ)
| .le, a,b => flag (a ≤ b)
| .eq, a,b => flag (a = b)
| .conj, a,b => flag (a = 1 ∧ b = 1)
| .disj, a,b => flag (a = 1 ∨ b = 1)

/-- Expression tree for word-level computations over an `m × m` Gram matrix and a row prefix. -/
inductive Expr (m : ℕ) where
| lit (z : ℤ) | len | radix | radius | atG (i j : Fin m) | rowWord (i : Fin m)
| bin (op : Op) (x y : Expr m)
| sum (k : ℕ) (f : Fin k → Expr m)
| all (k : ℕ) (f : Fin k → Expr m)

/-- The `i`-th entry of the newest-first list `p`, counted from the oldest end, and `0` when
`i` is out of range. -/
@[expose] def wordAt (p : List ℕ) (i : ℕ) : ℕ :=
  if i < p.length then (p[p.length - 1 - i]?).getD 0 else 0

@[simp] theorem wordAt_eq (p : List ℕ) (i : ℕ) :
    wordAt p i = (p.reverse[i]?).getD 0 := by
  by_cases h : i < p.length
  · rw [wordAt,ite_eq_left h,List.getElem?_reverse h]
  · have hh : p.reverse.length ≤ i := by simp; omega
    rw [wordAt, ite_eq_right h,List.getElem?_eq_none hh]; rfl

/-- Integer value of an expression on entry bound `E`, Gram matrix `G`, and row prefix `p`. -/
@[expose] def Expr.eval {m : ℕ} (E : ℕ) (G : ZMat m m) (p : List ℕ) : Expr m → ℤ
| .lit z => z
| .len => p.length
| .radix => Listing.radix E
| .radius => E
| .atG i j => G i j
| .rowWord i => wordAt p i.val
| .bin b x y => b.act (x.eval E G p) (y.eval E G p)
| .sum k f => ∑ i : Fin k, (f i).eval E G p
| .all k f => if (List.finRange k).all (fun i => decide ((f i).eval E G p = 1)) then 1 else 0

/-- The number of word instructions the meter charges for an expression when the prefix has
length `plen`, every loop iteration included. -/
@[expose] def Expr.ops {m : ℕ} (plen : ℕ) : Expr m → ℕ
| .lit _ | .len | .radix | .radius => 1
| .atG _ _ => 3
| .rowWord _ => plen+2
| .bin _ x y => x.ops plen + y.ops plen + 1
| .sum k f | .all k f => 2 + ∑ i : Fin k, ((f i).ops plen + 3)

/-- The number of words an expression holds at one time while it is evaluated: a binary
operation holds its left operand while it evaluates the right one, and a loop adds its
accumulator, index and bound to the largest need of its body. -/
@[expose] def Expr.regs {m : ℕ} : Expr m → ℕ
| .lit _ | .len | .radix | .radius | .atG _ _ | .rowWord _ => 4
| .bin _ x y => max x.regs (y.regs+1) + 1
| .sum k f | .all k f => 3 + Finset.univ.sup (fun i : Fin k => (f i).regs)

/-- The absolute value of each leaf and binary operation result is at most `L`.
Each loop length is at most `L`, and each body expression satisfies the same bounds.
A `sum` loop bounds the sum of absolute summand values by `L`, which bounds each
partial sum. An `all` loop requires `1 ≤ L` to bound its Boolean result. -/
@[expose] def Expr.safe {m : ℕ} (E L : ℕ) (G : ZMat m m) (p : List ℕ) : Expr m → Prop
| e@(.lit _) | e@.len | e@.radix | e@.radius | e@(.atG _ _) | e@(.rowWord _) =>
    (e.eval E G p).natAbs ≤ L
| e@(.bin _ x y) => x.safe E L G p ∧ y.safe E L G p ∧ (e.eval E G p).natAbs ≤ L
| .sum k f => k ≤ L ∧ (∀ i, (f i).safe E L G p) ∧
    (∑ i : Fin k, ((f i).eval E G p).natAbs) ≤ L
| .all k f => k ≤ L ∧ 1 ≤ L ∧ ∀ i, (f i).safe E L G p

/-- Expression computing the `j`-th power of the radix `2 * E + 1`. -/
@[expose] def powRadix {m : ℕ} : ℕ → Expr m
| 0 => .lit 1
| j+1 => .bin .mul (powRadix j) .radix

/-- Expression decoding entry `(i, j)` from the radix-encoded prefix row `i`. -/
@[expose] def coord {m n : ℕ} (i : Fin m) (j : Fin n) : Expr m :=
  .bin .sub (.bin .umod (.bin .udiv (.rowWord i) (powRadix j.val)) .radix) .radius

/-- Expression computing the inner product of decoded prefix rows `i` and `j`. -/
@[expose] def dot {m : ℕ} (n : ℕ) (i j : Fin m) : Expr m :=
  .sum n (fun k => .bin .mul (coord i k) (coord j k))

/-- Expression returning `1` when `x` belongs to alphabet `D`, and `0` otherwise. -/
@[expose] def letter {m : ℕ} : Alphabet → Expr m → Expr m
| .sign, x => .bin .disj (.bin .eq x (.lit 1)) (.bin .eq x (.lit (-1)))
| .ternary, x => .bin .disj (.bin .eq x (.lit (-1)))
    (.bin .disj (.bin .eq x (.lit 0)) (.bin .eq x (.lit 1)))
| .integers, _ => .lit 1

/-- Expression returning `1` when row `i` is not yet present in the prefix (`len ≤ i`). -/
@[expose] def inactive {m : ℕ} (i : Fin m) : Expr m := .bin .le .len (.lit i.val)

/-- Expression evaluating to `1` exactly when the prefix satisfies `valid` for `(m, n, D)`. -/
@[expose] def prefixTest (m n : ℕ) (D : Alphabet) : Expr m :=
  .bin .conj (.bin .le .len (.lit m))
    (.bin .conj (.all m (fun i => .bin .le (.lit 0) (.atG i i)))
      (.bin .conj
        (.all m (fun i => .bin .disj (inactive i) (.all n (fun j => letter D (coord i j)))))
        (.all m (fun i => .all m (fun j => .bin .disj (inactive i)
           (.bin .disj (inactive j) (.bin .eq (dot n i j) (.atG i j))))))))

@[simp] theorem eval_powRadix {m : ℕ} (E j : ℕ) (G : ZMat m m) (p : List ℕ) :
    (powRadix j : Expr m).eval E G p = ((radix E)^j : ℕ) := by
  induction j with
  | zero => simp [powRadix, Expr.eval]
  | succ j ih => simp [powRadix,Expr.eval,Op.act,ih,pow_succ]

@[simp] theorem eval_coord {m n : ℕ} (E : ℕ) (G : ZMat m m) (p : List ℕ)
    (i : Fin m) (j : Fin n) : (coord i j).eval E G p = decode E m n p i j := by
  simp only [coord,Expr.eval,Op.act,eval_powRadix,Int.toNat_natCast,wordAt_eq,decode_row,decodeRow]

@[simp] theorem eval_dot {m : ℕ} (E n : ℕ) (G : ZMat m m) (p : List ℕ)
    (i j : Fin m) : (dot n i j).eval E G p = rowGram (decode E m n p) i j := by
  simp [dot, Expr.eval,Op.act,rowGram,Matrix.mul_apply]

theorem eval_conj_iff {m : ℕ} (E : ℕ) (G : ZMat m m) (p : List ℕ) (x y : Expr m) :
    (Expr.bin .conj x y).eval E G p = 1 ↔ x.eval E G p = 1 ∧ y.eval E G p = 1 := flag_eq_one

theorem eval_disj_iff {m : ℕ} (E : ℕ) (G : ZMat m m) (p : List ℕ) (x y : Expr m) :
    (Expr.bin .disj x y).eval E G p = 1 ↔ x.eval E G p = 1 ∨ y.eval E G p = 1 := flag_eq_one

theorem eval_le_iff {m : ℕ} (E : ℕ) (G : ZMat m m) (p : List ℕ) (x y : Expr m) :
    (Expr.bin .le x y).eval E G p = 1 ↔ x.eval E G p ≤ y.eval E G p := flag_eq_one

theorem eval_eq_iff {m : ℕ} (E : ℕ) (G : ZMat m m) (p : List ℕ) (x y : Expr m) :
    (Expr.bin .eq x y).eval E G p = 1 ↔ x.eval E G p = y.eval E G p := flag_eq_one

@[simp] theorem eval_letter_iff {m : ℕ} (E : ℕ) (G : ZMat m m) (p : List ℕ)
    (D : Alphabet) (x : Expr m) :
    (letter D x).eval E G p = 1 ↔ D.Allows (x.eval E G p) := by
  cases D with
  | sign => simp only [letter,Alphabet.Allows,eval_disj_iff,eval_eq_iff]; rfl
  | ternary => simp only [letter,Alphabet.Allows,eval_disj_iff,eval_eq_iff]; rfl
  | integers => exact iff_of_true rfl trivial

@[simp] theorem eval_all_iff {m k : ℕ} (E : ℕ) (G : ZMat m m) (p : List ℕ)
    (f : Fin k → Expr m) :
    (Expr.all k f).eval E G p = 1 ↔ ∀ i, (f i).eval E G p = 1 := by
  simp [Expr.eval, List.all_eq_true]

/-- The length instruction gives the number of rows in the prefix. -/
theorem eval_len {m : ℕ} (E : ℕ) (G : ZMat m m) (p : List ℕ) :
    (Expr.len : Expr m).eval E G p = p.length := rfl
theorem eval_lit {m : ℕ} (E : ℕ) (G : ZMat m m) (p : List ℕ) (z : ℤ) :
    (Expr.lit z : Expr m).eval E G p = z := rfl
theorem eval_atG {m : ℕ} (E : ℕ) (G : ZMat m m) (p : List ℕ)
    (i j : Fin m) : (Expr.atG i j).eval E G p = G i j := rfl

theorem prefixTest_correct {m : ℕ} (E n : ℕ) (D : Alphabet) (G : ZMat m m) (p : List ℕ) :
    (prefixTest m n D).eval E G p = 1 ↔ valid E n D G p := by
  simp only [prefixTest, eval_conj_iff,eval_disj_iff,eval_le_iff,eval_eq_iff,
    eval_len,eval_lit,eval_atG,eval_all_iff,inactive,eval_letter_iff,eval_coord,eval_dot,
    valid, Int.ofNat_le]
  constructor
  · rintro ⟨hl,hg,hD,hG⟩
    refine ⟨hl,hg,?_,?_⟩
    · intro i hi; exact (hD i).resolve_left (by omega)
    · intro i j hi hj; exact ((hG i j).resolve_left (by omega)).resolve_left (by omega)
  · rintro ⟨hl,hg,hD,hG⟩
    refine ⟨hl,hg,?_,?_⟩
    · intro i; by_cases hi : i.val < p.length
      · exact Or.inr (hD i hi)
      · exact Or.inl (by omega)
    · intro i j; by_cases hi : i.val < p.length
      · right; by_cases hj : j.val < p.length
        · exact Or.inr (hG i j hi hj)
        · exact Or.inl (by omega)
      · exact Or.inl (by omega)

end HadamardCount.Listing.Instructions
