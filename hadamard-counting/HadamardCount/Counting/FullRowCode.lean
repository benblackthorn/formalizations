/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

/-!
# The code of a row recorded in full

A self-delimiting binary code for a list of integers. Each entry takes a marker bit,
a sign bit, its absolute value in unary and an end bit, and one final bit ends the
list, so the code of a list `l` has `1 + 3 |l| + ∑ |aᵢ|` bits (`word_length`). A
word of `n` bits decodes to a row of length `n`, padded with zeros, and a list of
at most `n` integers whose code has at most `n` bits is the decoding of such a word
(`exists_bits_of_list`).
-/

public section

namespace HadamardCount.Counting.FullRowCode

/-- The code of a list of integers: for each entry `a`, the bits `true`, `a < 0`, then
`|a|` bits `false` and an end bit `true`; a final `false` ends the list. -/
@[expose]
def word : List Int → List Bool
  | [] => [false]
  | a :: l => true :: decide (a < 0) :: (List.replicate a.natAbs false ++ true :: word l)

/-- Count the bits `false` before the next `true`, starting from `k`, and return the count
with the bits after that `true`. -/
@[expose]
def mag : List Bool → Nat → Nat × List Bool
  | [], k => (k, [])
  | true :: xs, k => (k, xs)
  | false :: xs, k => mag xs (k+1)

private theorem mag_rep (v k : Nat) (xs : List Bool) :
    mag (List.replicate v false ++ true :: xs) k = (k+v, xs) := by
  induction v generalizing k with
  | zero => simp [mag]
  | succ v ih =>
    rw [List.replicate_succ]
    simp only [List.cons_append, mag, ih]
    congr 1
    omega

/-- Read at most `k` entries from a list of bits. -/
@[expose]
def readWord : Nat → List Bool → List Int
  | 0, _ => []
  | k+1, true :: s :: bs =>
    let m := mag bs 0
    (if s then -(m.1 : Int) else (m.1 : Int)) :: readWord k m.2
  | _+1, _ => []

private theorem unmag (a : Int) :
    (if decide (a < 0) then -(a.natAbs : Int) else (a.natAbs : Int)) = a := by
  cases a <;> simp [Int.natAbs, Int.negSucc_eq] <;> omega

private theorem readWord_word (l : List Int) (k : Nat) (h : l.length ≤ k) (tail : List Bool) :
    readWord k (word l ++ tail) = l := by
  induction l generalizing k with
  | nil => cases k <;> rfl
  | cons a l ih =>
    cases k with
    | zero => simp at h
    | succ k =>
      have hk : l.length ≤ k := by simpa using h
      simp only [word, List.cons_append, List.append_assoc, readWord, mag_rep, Nat.zero_add,
        unmag, ih k hk]

/-- The row of length `n` that a word of `n` bits encodes, padded with zeros. -/
@[expose]
def decode {n : Nat} (b : Fin n → Bool) : Fin n → Int := fun j =>
  ((readWord n (List.ofFn b))[j.val]?).getD 0

/-- A word of `n` bits that decodes to `x`, if there is one, and the word of `n` bits
`false` otherwise. -/
@[expose]
noncomputable def encode {n : Nat} (x : Fin n → Int) : Fin n → Bool := by
  classical
  exact if h : ∃ b, decode b = x then h.choose else fun _ => false

/-- Decoding the encoding of a row that some word decodes to gives the row back. -/
theorem roundtrip {n : Nat} {x : Fin n → Int} (h : ∃ b, decode b = x) :
    decode (encode x) = x := by
  classical
  simp only [encode, dite_eq_left h]
  exact h.choose_spec

/-- The code of `l` has `1 + 3 |l| + ∑ |aᵢ|` bits. -/
theorem word_length (l : List Int) :
    (word l).length = 1 + 3*l.length + (l.map Int.natAbs).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [word, List.length_cons, List.length_append, List.length_replicate,
      List.map_cons, List.sum_cons, ih]
    omega

/-- A list of at most `n` integers whose code has at most `n` bits is the decoding of a word
of `n` bits, padded with zeros. -/
theorem exists_bits_of_list {n : Nat} (xs : List Int) (hx : xs.length ≤ n)
    (hw : (word xs).length ≤ n) :
    ∃ b : Fin n → Bool, decode b = (fun j : Fin n => (xs[j.val]?).getD 0) := by
  let tail := List.replicate (n-(word xs).length) false
  let w := word xs ++ tail
  have hlen : w.length = n := by
    simp only [w, tail, List.length_append, List.length_replicate]; omega
  let b (i : Fin n) : Bool := w[i.val]'(by omega)
  have hof : List.ofFn b = w := by
    apply List.ext_getElem
    · simp [hlen]
    · intro j hj'
      simp [b]
  refine ⟨b, ?_⟩
  funext j
  simp only [decode, hof, w, readWord_word xs n hx]

end HadamardCount.Counting.FullRowCode
