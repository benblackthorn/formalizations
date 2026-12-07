/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Listing.Program.SignedComposition

/-!
# The radix order of rows

`parts E` runs through the values of one entry from `E` down to `-E` as parts: the positive
magnitudes, then zero, then the negative magnitudes. `partDigit` is the digit `E + x` of
the value `x`, and `parts_digit_eq` shows that `parts` visits the digits `2E, ..., 0` in
decreasing order. `rowScan` chooses the entries of a row this way, last column first, and
`rowScan_eq` shows that, for every output function, it visits all radix codes below
`(2E+1)^n` in decreasing order. `Charges` records the output state, the word instructions
and the peak words of a row scan, and `rowOps_le` bounds the word instructions `depthOps` of
a full row scan by `scanFactor n * (2E+1)^n`.
-/

public section


namespace HadamardCount.Listing.RowScan

/-- Nonnegative base-`radix E` digit representing a signed part `p` within `[-E, E]`. -/
@[expose] def partDigit (E : ℕ) : Part → ℕ :=
  fun p => Part.casesOn p E (fun a => E + 1 + a) (fun a => E - 1 - a)

/-- Fold `f` over all signed parts of magnitude at most `E` in decreasing order from `E` down
to `-E`. -/
@[expose] def parts {σ : Type} (E : ℕ) (f : Part → σ → σ) (s : σ) : σ :=
  let pos := scan (fun a x => f (.positive a) x) E s
  let zero := f .zero pos
  scan (fun a x => f (.negative (E-1-a)) x) E zero

private theorem scan_below {σ : Type} (k : ℕ) (f g : ℕ → σ → σ)
    (h : ∀ i < k, ∀ a, f i a = g i a) (s : σ) : scan f k s = scan g k s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    change scan f k (f k s) = scan g k (g k s)
    rw [h k (by omega) s]
    exact ih (fun i hi => h i (by omega)) _

private theorem scan_add_segment {σ : Type} (f : ℕ → σ → σ) (a b : ℕ) (s : σ) :
    scan f (a+b) s = scan f a (scan (fun i => f (a+i)) b s) := by
  induction b generalizing s with
  | zero => rfl
  | succ b ih => exact ih (f (a+b) s)

private theorem scan_chunks {σ : Type} (f : ℕ → σ → σ) (k len : ℕ) (s : σ) :
    scan (fun i a => scan (fun j => f (i*len+j)) len a) k s = scan f (k*len) s := by
  induction k generalizing s with
  | zero => simp [scan]
  | succ k ih =>
    rw [Nat.succ_mul,scan_add_segment f (k*len) len]
    exact ih _

theorem parts_digit_eq {σ : Type} (E : ℕ) (f : ℕ → σ → σ) (s : σ) :
    parts E (fun p => f (partDigit E p)) s = scan f (radix E) s := by
  unfold parts
  change scan (fun a => f (E-1-(E-1-a))) E
    (f E (scan (fun a => f (E+1+a)) E s)) = _
  rw [scan_below E _ f (fun i hi a => by rw [show E-1-(E-1-i) = i by omega])]
  have hb : radix E = (E+1)+E := by unfold radix; omega
  rw [hb,scan_add_segment]
  rfl

/-- Recursively extend radix code `word` by `k` more coordinates in decreasing order and pass
each completed code to `emit`. -/
@[expose] def descend {σ : Type} (E : ℕ) (emit : ℕ → σ → σ) : ℕ → ℕ → σ → σ
  | 0, word, s => emit word s
  | k+1, word, s => parts E
        (fun p a => descend E emit k (word*radix E+partDigit E p) a) s

/-- Enumerate all length-`n` radix codes below `(radix E)^n` in decreasing order via `emit`. -/
@[expose] def rowScan {σ : Type} (E n : ℕ) (emit : ℕ → σ → σ) (s : σ) : σ := descend E emit n 0 s

private theorem descend_eq {σ : Type} (E : ℕ) (emit : ℕ → σ → σ) (k word :
    ℕ) (s : σ) :
    descend E emit k word s =
      scan (fun i => emit (word*(radix E)^k+i)) ((radix E)^k) s := by
  induction k generalizing word s with
  | zero => simp [descend,scan]
  | succ k ih =>
    let step (i : ℕ) (a : σ) := descend E emit k (word*radix E+i) a
    change parts E (fun p => step (partDigit E p)) s = _
    rw [parts_digit_eq]
    dsimp [step]
    simp_rw [ih]
    have hh (i j : ℕ) : (word*radix E+i)*(radix E)^k+j =
        word*(radix E)^(k+1)+(i*(radix E)^k+j) := by rw [pow_succ]; ring
    simp_rw [hh]
    have h := scan_chunks (fun i => emit (word*(radix E)^(k+1)+i)) (radix E) ((radix E)^k) s
    exact h.trans (congrArg (fun z => scan (fun i => emit (word*(radix E)^(k+1)+i)) z s)
      (pow_succ' (radix E) k).symm)

theorem rowScan_eq {σ : Type} (E n : ℕ) (emit : ℕ → σ → σ) (s : σ) :
    rowScan E n emit s = scan emit ((radix E)^n) s := by
  simpa [rowScan] using descend_eq E emit n 0 s

theorem partDigit_spec (E : ℕ) (p : Part) (h : p.mag ≤ E) :
    partDigit E p < radix E ∧ (partDigit E p : ℤ) - E = p.value := by
  cases p with
  | zero => simp [partDigit,Part.value,radix]; omega
  | positive a =>
    change a+1 ≤ E at h
    change E+1+a < 2*E+1 ∧ ((E+1+a:ℕ):ℤ)-E = ((a+1:ℕ):ℤ)
    omega
  | negative a =>
    change a+1 ≤ E at h
    change E-1-a < 2*E+1 ∧ ((E-1-a:ℕ):ℤ)-E = -((a+1:ℕ):ℤ)
    omega

/-- Coordinate zero of a code extended by a bounded part is the value of that part. -/
theorem decode_extend_part_zero (E d w : ℕ) (p : Part) (hp : p.mag ≤ E) :
    decodeRow E (d+1) (w*radix E+partDigit E p) 0 = p.value := by
  obtain ⟨hd, hv⟩ := partDigit_spec E p hp
  simp only [decodeRow, Fin.val_zero, pow_zero, Nat.div_one]
  rw [Nat.mul_comm w, Nat.add_comm (radix E*w), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd, hv]

/-- The successor coordinates of a code extended by a bounded part give the old row. -/
theorem decode_extend_part_succ (E d w : ℕ) (p : Part) (hp : p.mag ≤ E) (i : Fin d) :
    decodeRow E (d+1) (w*radix E+partDigit E p) i.succ = decodeRow E d w i := by
  have hb : 0 < radix E := by unfold radix; omega
  have hdiv : (w*radix E+partDigit E p)/radix E = w := by
    rw [Nat.mul_comm w, Nat.add_comm (radix E*w), Nat.add_mul_div_left _ _ hb,
      Nat.div_eq_of_lt (partDigit_spec E p hp).1, Nat.zero_add]
  calc
    _ = decodeRow E d ((w*radix E+partDigit E p)/radix E) i := by
      simp only [decodeRow, Fin.val_succ, Nat.div_div_eq_div_mul, pow_succ']
    _ = _ := by rw [hdiv]

theorem extend_fits (E d word : ℕ) (p : Part) (hp : p.mag ≤ E)
    (hw : word < (radix E)^d) :
    word*radix E+partDigit E p < (radix E)^(d+1) := by
  have h := Nat.mul_le_mul_right (radix E) (Nat.succ_le_of_lt hw)
  rw [Nat.succ_mul] at h
  rw [pow_succ]; have := (partDigit_spec E p hp).1; omega

theorem parts_congr_valid {σ : Type} (E : ℕ) (f g : Part → σ → σ)
    (h : ∀ p : Part, p.mag ≤ E → ∀ a, f p a = g p a) (s : σ) :
    parts E f s = parts E g s := by
  have hp := scan_below E (fun i => f (.positive i)) (fun i => g (.positive i))
    (fun i hi => h _ (by change i+1 ≤ E; omega)) s
  have hn (a : σ) := scan_below E
    (fun i => f (.negative (E-1-i))) (fun i => g (.negative (E-1-i)))
    (fun i hi => h _ (by change E-1-i+1 ≤ E; omega)) a
  unfold parts; rw [hn,h .zero (Nat.zero_le _),hp]

/-- The output state, the word instructions charged and the peak number of words held by a
row scan. -/
structure Charges (σ : Type) where
  /-- Output state produced by the row scan. -/
  outputState : σ
  /-- Total word instructions charged by the row scan. -/
  ops : ℕ
  /-- Peak number of working words held during the row scan. -/
  peak : ℕ

/-- Upper bound on the word instructions of a full row scan of depth `k` at bound `E`. -/
@[expose] def depthOps (E : ℕ) : ℕ → ℕ
  | 0 => 2
  | k+1 => 4+radix E*(16+depthOps E k)

/-- Per-code overhead multiplier `32 * (n + 1)` bounding `depthOps E n`. -/
@[expose] def scanFactor (n : ℕ) := 32*(n+1)
theorem rowOps_le (E n : ℕ) : depthOps E n ≤ scanFactor n * (radix E)^n := by
  unfold scanFactor
  induction n with
  | zero => simp [depthOps]
  | succ k ih =>
    have hb : 0 < radix E := by unfold radix; omega
    have hb1 : radix E ≤ (radix E)^k * radix E := Nat.le_mul_of_pos_left _ (pow_pos hb _)
    have hb2 : 1 ≤ (radix E)^k * radix E := le_trans hb hb1
    calc
      depthOps E (k+1) ≤ 4+radix E*(16+32*(k+1)*(radix E)^k) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left ih _)) _
      _ = 4+16*radix E + 32*(k+1)*((radix E)^k*radix E) := by ring
      _ ≤ 32*((radix E)^k*radix E)+32*(k+1)*((radix E)^k*radix E) :=
        Nat.add_le_add_right (by omega) _
      _ = _ := by rw [pow_succ]; ring

end HadamardCount.Listing.RowScan
