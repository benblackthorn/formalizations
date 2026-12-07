/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Counting.CountingRealizations
public import HadamardCount.Statements.Listing

/-!
# Realizations over an alphabet, radix codes and the prefix test

The statement of Theorem 5.1 defines the set `boundedRealizations D B G` of realizations of
`G` with entries in the alphabet `D` and within the entry bound `B`, and `clip B G`, the
maximum of `0` and the diagonal entries of `G`, capped by a finite `B`.
By `entry_clipped`, the absolute value of each entry of such a realization is at most
`clip B G`. A row with entries in `[-E, E]` has the radix code `code E n`, with the digit
`E + x` for the entry `x` and the radix `2E+1` at every position.
The lemmas `decode_encode` and `decodeRow_inj` show that the code determines the row.

The prefix test `valid` requires at most `m` row codes and a nonnegative diagonal of `G`.
The decoded rows must have entries in the alphabet and realize the matching principal
submatrix of `G`.
-/

public section



namespace HadamardCount.Listing

/-- `Decidable` instance for alphabet membership `D.Allows z`. -/
scoped instance (D : Alphabet) (z : ℤ) : Decidable (D.Allows z) := by
  cases D <;> dsimp [Alphabet.Allows] <;> infer_instance

theorem diag_le_maxDiag {m : ℕ} (G : ZMat m m) (i : Fin m) : G i i ≤ (maxDiag G : ℤ) := by
  have h : (G i i).toNat ≤ maxDiag G := by
    apply Finset.le_sup (f := fun i => (G i i).toNat); simp
  omega

theorem entry_clipped {m n : ℕ} {D : Alphabet} {B : Option ℕ} {G : ZMat m m} {A : ZMat m n}
    (hA : A ∈ boundedRealizations D B G) (i : Fin m) (j : Fin n) :
    -((clip B G : ℕ) : ℤ) ≤ A i j ∧ A i j ≤ (clip B G : ℕ) := by
  rcases hA with ⟨hg, hD⟩
  obtain ⟨hlo, hhi⟩ := Counting.entry_mem_diag_interval (show A ∈ realizations m n G from hg) i j
  have hd := diag_le_maxDiag G i
  have hb := (hD i j).2
  cases B with
  | none => simp only [clip]; omega
  | some b =>
    change -(b : ℤ) ≤ A i j ∧ A i j ≤ b at hb
    simp only [clip, Nat.cast_min]; omega

/-- Radix `2 * E + 1` used to encode integer entries in `[-E, E]`. -/
@[expose] def radix (E : ℕ) : ℕ := 2*E+1

/-- Decode the `j`-th integer entry in `[-E, E]` from base-`radix E` row code `k`. -/
@[expose] def decodeRow (E n : ℕ) (k : ℕ) (j : Fin n) : ℤ :=
  ((k / (radix E)^j.val % (radix E) : ℕ) : ℤ) - (E : ℤ)

theorem decodeRow_bounds (E n k : ℕ) (j : Fin n) :
    -(E : ℤ) ≤ decodeRow E n k j ∧ decodeRow E n k j ≤ (E : ℤ) := by
  have hb : 0 < radix E := by dsimp [radix]; omega
  let w := k / (radix E)^j.val % radix E
  have h : w < 2*E+1 := Nat.mod_lt _ hb
  change -(E : ℤ) ≤ (w:ℤ)-E ∧ (w:ℤ)-E ≤ E
  omega

private theorem base_pos (E : ℕ) : 0 < radix E := by unfold radix; omega

/-- Nonnegative digit `(z + E).toNat` representing an entry `z ∈ [-E, E]` in base `radix E`. -/
@[expose] def digit (E : ℕ) (z : ℤ) := (z+E).toNat
private theorem digit_lt {E : ℕ} {z : ℤ} (h : -(E:ℤ)≤z ∧ z≤E) : digit E z<radix E := by
  unfold digit radix; omega

/-- Encode an `n`-entry integer row with entries in `[-E, E]` as a natural number in base
`radix E`. -/
@[expose] def code (E : ℕ) : (n : ℕ) → (Fin n → ℤ) → ℕ
  | 0, _ => 0
  | n+1, a => digit E (a 0) + radix E * code E n (fun j => a j.succ)

theorem code_lt (E n : ℕ) (a : Fin n → ℤ) (h : ∀ j, -(E:ℤ) ≤ a j ∧ a j ≤ E) :
    code E n a < (radix E)^n := by
  induction n with
  | zero => simp [code]
  | succ n ih =>
    let k := code E n (fun j => a j.succ)
    have h₀ := digit_lt (h 0)
    have h₁ : k < (radix E)^n := ih _ (fun j => h j.succ)
    calc
      code E (n+1) a < radix E + radix E*k := Nat.add_lt_add_right h₀ _
      _ = radix E * (k+1) := by ring
      _ ≤ radix E * (radix E)^n := Nat.mul_le_mul_left _ h₁
      _ = (radix E)^(n+1) := (pow_succ' ..).symm

/-- Encode an `n`-entry integer row with entries in `[-E, E]` as a bounded code in
`Fin ((radix E)^n)`. -/
@[expose] def encodeRow (E n : ℕ) (a : Fin n → ℤ) (h : ∀ j, -(E:ℤ) ≤ a j ∧ a j ≤ E) :
    Fin ((radix E)^n) := ⟨code E n a,code_lt E n a h⟩

private theorem decode_tail (E n k : ℕ) (j : Fin n) :
    decodeRow E (n+1) k j.succ = decodeRow E n (k/radix E) j := by
  simp only [decodeRow, Fin.val_succ, Nat.div_div_eq_div_mul, pow_succ']

theorem decode_encode {E n : ℕ} (a : Fin n → ℤ) (h : ∀ j, -(E:ℤ) ≤ a j ∧ a j ≤ E) :
    decodeRow E n (encodeRow E n a h).val = a := by
  induction n with
  | zero => funext j; exact j.elim0
  | succ n ih =>
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · have hd := digit_lt (h 0)
      simp only [encodeRow,code,decodeRow, Fin.val_zero,pow_zero,Nat.div_one,
        Nat.add_mul_mod_self_left]
      rw [Nat.mod_eq_of_lt hd]
      unfold digit
      have := h 0
      omega
    · rw [decode_tail]
      change decodeRow E n ((digit E (a 0)+radix E * code E n (fun j => a j.succ))/radix E) i = _
      rw [Nat.add_mul_div_left _ _ (base_pos E),Nat.div_eq_of_lt (digit_lt (h 0)),Nat.zero_add]
      exact congrFun (ih (fun l => a l.succ) (fun l => h l.succ)) i

theorem decodeRow_inj {E n k l : ℕ} (hk : k < (radix E)^n) (hl : l < (radix E)^n)
    (he : decodeRow E n k = decodeRow E n l) : k=l := by
  induction n generalizing k l with
  | zero => simp at hk hl; omega
  | succ n ih =>
    have hz := congrFun he 0
    simp only [decodeRow,Fin.val_zero,pow_zero,Nat.div_one] at hz
    have hm : k % radix E = l % radix E := by omega
    have ht : decodeRow E n (k / radix E) = decodeRow E n (l / radix E) := by
      funext i; simpa only [←decode_tail] using congrFun he i.succ
    have hdiv (t : ℕ) (ht : t < (radix E)^(n+1)) : t/radix E < (radix E)^n :=
      (Nat.div_lt_iff_lt_mul (base_pos E)).mpr (by simpa only [pow_succ] using ht)
    have hq := ih (hdiv k hk) (hdiv l hl) ht
    calc k = k % radix E + radix E * (k / radix E) := (Nat.mod_add_div ..).symm
         _ = l % radix E + radix E * (l / radix E) := by rw [hm,hq]
         _ = l := Nat.mod_add_div ..

/-- Decode a newest-first list `p` of row codes into an `m × n` integer matrix, padding missing
rows with `0`. -/
@[expose] def decode (E m n : ℕ) (p : List ℕ) : ZMat m n :=
  Matrix.of (fun i => decodeRow E n ((p.reverse[i.val]?).getD 0))

@[simp] theorem decode_row (E m n : ℕ) (p : List ℕ) (i : Fin m) (j : Fin n) :
    decode E m n p i j = decodeRow E n ((p.reverse[i.val]?).getD 0) j := rfl

/-- Prefix validity predicate: `p` has length at most `m`, `G` has nonnegative diagonal, and
decoded rows satisfy the alphabet and Gram constraints. -/
@[expose] def valid {m : ℕ} (E n : ℕ) (D : Alphabet) (G : ZMat m m) (p : List ℕ) : Prop :=
  p.length ≤ m ∧ (∀ i, 0 ≤ G i i) ∧
  (∀ i : Fin m, i.val < p.length → ∀ j, D.Allows (decode E m n p i j)) ∧
  (∀ i j : Fin m, i.val < p.length → j.val < p.length → rowGram (decode E m n p) i j = G i j)

/-- `Decidable` instance for `valid E n D G p`. -/
scoped instance {m : ℕ} (E n : ℕ) (D : Alphabet) (G : ZMat m m) (p : List ℕ) :
    Decidable (valid E n D G p) :=
  let A := decode E m n p
  let b := decide (p.length ≤ m) &&
    (List.finRange m).all (fun i => decide (0 ≤ G i i)) &&
    (List.finRange m).all (fun i => decide (p.length ≤ i.val) ||
      (List.finRange n).all (fun j => decide (D.Allows (A i j)))) &&
    (List.finRange m).all (fun i => (List.finRange m).all (fun j =>
      decide (p.length ≤ i.val) || decide (p.length ≤ j.val) || decide (rowGram A i j = G i j)))
  decidable_of_iff (b = true) (by
    simp only [b,A,valid,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,List.mem_finRange,
      forall_true_left,decide_eq_true_eq]
    grind)

end HadamardCount.Listing
