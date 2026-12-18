module

public import ConductorDescent.Applications.DigitTally
public import ConductorDescent.Applications.OddColumns

/-!
# Signed sums of a row of coefficients

Track the five possible sums as signs are assigned to consecutive
coefficients. The value at a complete signing occurs in the final
list, including the case of zero coefficients.
-/

public section

namespace ConductorDescent.SparseRows

open DigitCheck

/-- Attainable signed sums of the first i coefficients. -/
@[expose]
def scan (q : ℕ) (s : ℕ → Lanes) : ℕ → ℕ → ℕ
  | 0, j => if j = 0 then DigitCheck.mask q else 0
  | i + 1, j =>
    let x := s i
    let f := fun l => OddCatalog.small (scan q s i) l
    let gaps := fun h => f ((j + h) % 5) ||| f ((j + (5 - h)) % 5)
    DigitCheck.choose (x.nz &&& DigitCheck.mask q)
      (DigitCheck.choose (x.two &&& DigitCheck.mask q) (gaps 2) (gaps 1)) (f j)

/-- Scalar product at a single position of the bank of sign problems. -/
@[expose]
def scalar (p n : ℕ) (s : ℕ → Lanes) (x : Word) : ZMod 5 :=
  ∑ i ∈ Finset.range n, (s i).atBit p * x i

variable {q p n : ℕ} {s : ℕ → Lanes} {x : Word}

private theorem step (a b : ZMod 5) (hb : b = 1 ∨ b = -1) (z h t : Bool)
    (f : ℕ → Bool) (hf : f a.val = true) :
    let j := (a + value z h t * b).val
    let gaps := fun r => f ((j + r) % 5) || f ((j + (5 - r)) % 5)
    (if z then if h then gaps 2 else gaps 1 else f j) = true := by
  have he : ∀ (c d : ZMod 5), (d = 1 ∨ d = -1) → ∀ (u v w : Bool),
      let j := (c + value u v w * d).val
      let h := if v then 2 else 1
      if u then (j + h) % 5 = c.val ∨ (j + (5 - h)) % 5 = c.val
        else j = c.val := by decide
  specialize he a b hb z h t
  dsimp only
  cases z <;> cases h <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, Bool.or_eq_true] at he ⊢
  all_goals first | rwa [he] | rcases he with he | he <;> rw [he, hf] <;> simp

theorem attainable (hp : p < q) (sx : ∀ i < n, x i = 1 ∨ x i = -1) :
    (scan q s n (scalar p n s x).val).testBit p = true := by
  induction n with
  | zero => simp [scalar, scan, mask_bit hp]
  | succ n ih =>
    rw [scalar, Finset.sum_range_succ]
    change (scan q s (n + 1) (scalar p n s x + (s n).atBit p * x n).val).testBit p = true
    rw [scan]
    simp only [OddCatalog.small_eq, choose_bit, Nat.testBit_and, mask_bit hp, Bool.and_true,
      Nat.testBit_or]
    have he := step (scalar p n s x) (x n) (sx n (by omega)) ((s n).nz.testBit p)
      ((s n).two.testBit p) ((s n).neg.testBit p)
      (fun j => (scan q s n j).testBit p) (ih (fun i hi => sx i (by omega)))
    exact he

end ConductorDescent.SparseRows
