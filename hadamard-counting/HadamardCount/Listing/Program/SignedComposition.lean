/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Listing.Program.ListingBasic

/-!
# Signed compositions

A row is a signed composition: each entry is a `Part`, zero or a sign with a positive
magnitude. `compositionRow` reads the parts of a row from its radix code.
`compositionListTo_eq` shows that the search with rows read as parts agrees
with `listTo`.
-/

public section


namespace HadamardCount.Listing

/-- Signed integer entry represented as zero or a sign with positive magnitude `pred + 1`. -/
inductive Part where
  | zero
  | positive (pred : ℕ)
  | negative (pred : ℕ)

/-- Integer value represented by a `Part`. -/
@[expose] def Part.value : Part → ℤ
  | .zero => 0
  | .positive a => Int.ofNat (a+1)
  | .negative a => Int.negSucc a

/-- Convert an integer into its `Part` representation. -/
@[expose] def Part.ofInt : ℤ → Part
  | .ofNat 0 => .zero
  | .ofNat (n+1) => .positive n
  | .negSucc n => .negative n

theorem Part.value_ofInt (z : ℤ) : (Part.ofInt z).value = z := by
  cases z with
  | ofNat a => cases a <;> rfl
  | negSucc _ => rfl

/-- Nonnegative magnitude of a `Part`. -/
@[expose] def Part.mag : Part → ℕ
  | .zero => 0
  | .positive a | .negative a => a+1

/-- An integer in `[-E, E]` gives a part with magnitude at most `E`. -/
theorem Part.mag_ofInt_le (E : ℕ) {v : ℤ} (h₁ : -(E : ℤ) ≤ v) (h₂ : v ≤ E) :
    (Part.ofInt v).mag ≤ E := by
  cases v with
  | ofNat a =>
    cases a <;> simp [Part.ofInt, Part.mag] at *; omega
  | negSucc a =>
    simp [Part.ofInt, Part.mag, Int.negSucc_eq] at *
    omega

/-- The parts of the row with radix code `k`: each entry is zero, or a sign and a positive
magnitude. -/
@[expose] def compositionRow (E n k : ℕ) (j : Fin n) : Part :=
  Part.ofInt (decodeRow E n k j)

/-- Decode a newest-first list `p` of row codes into an `m × n` integer matrix via
`compositionRow`. -/
@[expose] def compositionMatrix (E m n : ℕ) (p : List ℕ) : ZMat m n :=
  Matrix.of (fun i j => (compositionRow E n ((p.reverse[i.val]?).getD 0) j).value)

theorem compositionMatrix_eq (E m n : ℕ) (p : List ℕ) :
    compositionMatrix E m n p = decode E m n p := by
  ext i j; apply Part.value_ofInt

/-- The prefix test on rows read as parts: the prefix has at most `m` rows, the diagonal of
`G` is nonnegative, every entry of a prefix row lies in the alphabet, and the prefix rows
realize the matching principal submatrix of `G`. -/
@[expose] def compositionGood {m : ℕ} (E n : ℕ) (D : Alphabet) (G : ZMat m m) (p : List ℕ) : Bool :=
  let A := compositionMatrix E m n p
  decide (p.length ≤ m) &&
    (List.finRange m).all (fun i => decide (0 ≤ G i i)) &&
    (List.finRange m).all (fun i => decide (p.length ≤ i.val) ||
      (List.finRange n).all (fun j => decide (D.Allows (A i j)))) &&
    (List.finRange m).all (fun i => (List.finRange m).all (fun j =>
      decide (p.length ≤ i.val) || decide (p.length ≤ j.val) || decide (rowGram A i j = G i j)))

theorem compositionGood_eq {m : ℕ} (E n : ℕ) (D : Alphabet) (G : ZMat m m) :
    compositionGood E n D G = good E n D G := by
  funext p; apply Bool.eq_iff_iff.mpr
  simp only [compositionGood, compositionMatrix_eq,good,Bool.and_eq_true,Bool.or_eq_true,
    List.all_eq_true, List.mem_finRange,forall_true_left, decide_eq_true_eq,valid]
  grind

/-- Depth-first listing search reading rows through `compositionRow` and `compositionGood`. -/
@[expose] def compositionListTo {m : ℕ} (n : ℕ) (D : Alphabet) (B : Option ℕ) (G : ZMat m m)
    {σ : Type} (emit : ZMat m n → σ → σ) (s : σ) : σ :=
  let E := clippedBound D B G
  search ((radix E)^n) (compositionGood E n D G)
    (fun p a => emit (compositionMatrix E m n p) a) m [] s

theorem compositionListTo_eq {m : ℕ} (n : ℕ) (D : Alphabet) (B : Option ℕ) (G : ZMat m m)
    {σ : Type} (emit : ZMat m n → σ → σ) (s : σ) :
    compositionListTo n D B G emit s = listTo n D B G emit s := by
  unfold compositionListTo listTo
  simp_rw [compositionGood_eq,compositionMatrix_eq]

end HadamardCount.Listing
