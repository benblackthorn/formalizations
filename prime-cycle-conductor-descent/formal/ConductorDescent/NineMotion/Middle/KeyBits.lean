module

public import ConductorDescent.NineMotion.Middle.Linear
import ConductorDescent.Applications.TripleColumns

/-!
# Bit columns and ternary digits

The low and high bits of a field distinguish −1, 0 and 1.
The fourth digit, allowed only at lag one, also has positive
sign. Negation interchanges the positive and negative marks.
-/

public section

namespace ConductorDescent.NineMotion.Middle.Scan

open Lanes Pentagon.Binary OddCatalog

section

variable (n w z : ℕ)

/-- Low bit of skew digit i, aligned across all fields. -/
@[expose] def lo (i : ℕ) : ℕ :=
  small (fun x => (z >>> (2*place x)) &&& stripe n w) i

/-- High bit of skew digit i in each field. -/
@[expose] def hi (i : ℕ) : ℕ :=
  small (fun x => (z >>> (2*place x+1)) &&& stripe n w) i

/-- Flag the words whose digit at i represents zero. -/
@[expose] def zero (i : ℕ) : ℕ :=
  small (fun x => lo n w z x &&& (stripe n w ^^^ hi n w z x)) i

/-- Flag the words whose digit at i represents minus one. -/
@[expose] def below (i : ℕ) : ℕ :=
  small (fun x => stripe n w ^^^ (lo n w z x ||| hi n w z x)) i

/-- Bit j of each comparison key after dilation by d. -/
@[expose] def marks (d j : ℕ) : ℕ :=
  let a := (d*(14-j/2))%29
  let i := if a ≤ 14 then a-1 else 28-a
  if j%2 = 0 then zero n w z i
  else if a ≤ 14 then hi n w z i else below n w z i

end

variable {n w r i : ℕ}

theorem digit_bits (hw : 32 ≤ w) (z : ℕ) (hr : r < n) (he : i < 14) :
    (lo n w z i).testBit (r*w) =
      (piece (item w z r) (2*place i) 2).testBit 0 ∧
    (hi n w z i).testBit (r*w) =
      (piece (item w z r) (2*place i) 2).testBit 1 := by
  have h := place_bound he
  simp only [lo,hi,small_eq,Nat.testBit_and,one (by omega : 0 < w) hr,
    Bool.and_true,Nat.testBit_shiftRight,item,piece,Nat.testBit_mod_two_pow,
    Nat.reduceLT,decide_true,Bool.true_and,Nat.add_zero,
    cell_bit w z r (by omega : 2*place i < 28),
    cell_bit w z r (by omega : 2*place i+1 < 28)]
  rw [Nat.add_comm (2*place i),Nat.add_comm (2*place i+1)]
  exact ⟨rfl,rfl⟩

theorem sign_bits (hw : 32 ≤ w) (z : ℕ) (hr : r < n) (he : i < 14) :
    ((lo n w z i).testBit (r*w) && (hi n w z i).testBit (r*w)) =
        decide (slope (item w z r) i = 2) ∧
    (zero n w z i).testBit (r*w) = decide (slope (item w z r) i = 0) ∧
    (hi n w z i).testBit (r*w) = decide (0 < slope (item w z r) i) ∧
    (below n w z i).testBit (r*w) = decide (slope (item w z r) i < 0) := by
  obtain ⟨a,b⟩ := digit_bits hw z hr he
  simp only [zero,below,small_eq,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,
    one (by omega : 0 < w) hr,a,b,slope]
  have ht : ∀ x : Fin 4,
      (x.val.testBit 0 && x.val.testBit 1) = decide ((x.val:ℤ)-1 = 2) ∧
      (x.val.testBit 0 && (true ^^ x.val.testBit 1)) = decide ((x.val:ℤ)-1 = 0) ∧
      x.val.testBit 1 = decide (0 < (x.val:ℤ)-1) ∧
      (true ^^ (x.val.testBit 0 || x.val.testBit 1)) = decide ((x.val:ℤ)-1 < 0) := by decide
  exact ht ⟨_,piece_lt (item w z r) (2*place i) 2⟩

theorem rank_marks (hw : 32 ≤ w) (z d : ℕ) (hr : r < n) :
    rank (fun j => (marks n w z d j).testBit (r*w)) 28 = code (item w z r) d := by
  apply Triples.rank_congr
  intro j _
  let a := (d*(14-j/2))%29
  have hb := Nat.mod_lt (d*(14-j/2)) (by decide : 0 < 29)
  have h : a < 29 := hb
  change (marks n w z d j).testBit (r*w) =
    (if j%2 = 0 then decide (directed (item w z r) a = 0)
    else decide (0 < directed (item w z r) a))
  unfold marks
  dsimp only
  by_cases ha : a ≤ 14
  · obtain ⟨_,h0,h1,_⟩ := sign_bits hw z hr (show a-1 < 14 by omega)
    simp only [show d*(14-j/2)%29 = a from rfl,directed,ite_eq_left ha]
    split <;> assumption
  obtain ⟨_,h0,_,h2⟩ := sign_bits hw z hr (show 28-a < 14 by omega)
  simp only [show d*(14-j/2)%29 = a from rfl,directed,ite_eq_right ha,neg_eq_zero,neg_pos]
  split <;> assumption

end ConductorDescent.NineMotion.Middle.Scan
