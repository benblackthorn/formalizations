module

public import ConductorDescent.NineMotion.Middle.KeyBits
public import ConductorDescent.NineMotion.Middle.Threshold

/-!
# Simultaneous comparison of dilations

At a differing bit the new comparison is the digit on the
left. At an equal bit retain the old result. This works with
arbitrarily many entries without constructing a complement
outside the active bits.
-/

public section

namespace ConductorDescent.NineMotion.Middle.Scan

open Lanes OddCatalog

/-- Strict comparison in each bit column. -/
@[expose] def greater (f g : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 =>
    let a := greater f g j
    a ^^^ ((f j ^^^ g j) &&& (f j ^^^ a))

theorem greater_bit (f g : ℕ → ℕ) (a k : ℕ) :
    (greater f g k).testBit a = true ↔
      rank (fun j => (g j).testBit a) k < rank (fun j => (f j).testBit a) k := by
  induction k with
  | zero => simp [greater,rank]
  | succ k ih =>
    have hf := rank_bound (fun j => (f j).testBit a) k
    have hg := rank_bound (fun j => (g j).testBit a) k
    rw [greater]
    rw [Nat.testBit_xor,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_xor,rank,rank]
    cases (f k).testBit a <;> cases (g k).testBit a <;>
      cases he : (greater f g k).testBit a <;>
      simp only [he, Bool.false_eq_true,Bool.true_and,Bool.false_and,Bool.true_xor,
        Bool.false_xor,Bool.not_true,Bool.not_false,ite_true,ite_false,
        false_iff,true_iff] at ih ⊢ <;> omega

/-- Flag each word exceeded by at least one of its first d dilations. -/
@[expose] def beaten (n w z : ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 =>
    beaten n w z d ||| greater (marks n w z (d+1)) (marks n w z 1) 28

/-- Only words with leading slope one require this comparison. -/
@[expose] def maximal (n w z : ℕ) : ℕ :=
  let need := hi n w z 0 &&& (stripe n w ^^^ lo n w z 0)
  if need = 0 then stripe n w
  else stripe n w ^^^ (need &&& beaten n w z 28)

/-- All three conditions on a key. -/
@[expose] def sweep (n w z : ℕ) := pass n w z 14 &&& maximal n w z

variable {n w r : ℕ}

theorem beaten_bit (hw : 32 ≤ w) (z : ℕ) (hr : r < n) (m : ℕ) :
    (beaten n w z m).testBit (r*w) = false ↔
      ∀ d, 0 < d → d ≤ m → code (item w z r) d ≤ code (item w z r) 1 := by
  induction m with
  | zero => simp [beaten]
  | succ m ih =>
    rw [beaten,Nat.testBit_or,Bool.or_eq_false_iff,ih,← Bool.not_eq_true,greater_bit,
      rank_marks hw z _ hr,rank_marks hw z _ hr,not_lt]
    constructor
    · rintro ⟨h,ht⟩ d hd he
      rcases he.eq_or_lt with rfl|hh
      · exact ht
      exact h d hd (Nat.le_of_lt_succ hh)
    intro h
    exact ⟨fun d hd he => h d hd (by omega),h _ (by omega) le_rfl⟩

theorem maximal_bit (hw : 32 ≤ w) (z : ℕ) (hr : r < n) :
    (maximal n w z).testBit (r*w) = true ↔
      (slope (item w z r) 0 = 1 → ∀ d, 0 < d → d < 29 →
        code (item w z r) d ≤ code (item w z r) 1) := by
  let a := hi n w z 0 &&& (stripe n w ^^^ lo n w z 0)
  have h := one (by omega : 0 < w) hr
  have ha : a.testBit (r*w) = true ↔ slope (item w z r) 0 = 1 := by
    obtain ⟨h2,_,hp,_⟩ := sign_bits hw z hr (show 0 < 14 by decide)
    have hs := slope_range (item w z r) 0
    have hb := congrArg (· = true) h2
    have hc := congrArg (· = true) hp
    simp only [Bool.and_eq_true,decide_eq_true_eq,eq_iff_iff] at hb hc
    unfold a
    rw [Nat.testBit_and,Nat.testBit_xor,h,Bool.true_xor]
    cases hl : (lo n w z 0).testBit (r*w) <;> cases hh : (hi n w z 0).testBit (r*w) <;>
      simp only [hl,hh,Bool.false_eq_true,Bool.not_false,Bool.not_true,Bool.and_true,
        Bool.and_false,false_and,true_and,false_iff,true_iff] at hb hc ⊢ <;> omega
  have ht : maximal n w z = stripe n w ^^^ (a &&& beaten n w z 28) := by
    change (if a = 0 then stripe n w else stripe n w ^^^ (a &&& beaten n w z 28)) = _
    split
    · rename_i he
      change a = 0 at he
      rw [he,Nat.zero_and,Nat.xor_zero]
    rfl
  rw [ht,Nat.testBit_xor,h,Bool.true_xor,Bool.not_eq_true',Nat.testBit_and,
    Bool.and_eq_false_iff,
    beaten_bit hw _ hr,← Bool.not_eq_true,ha]
  exact or_iff_not_imp_left.trans (by simp only [not_not,Nat.lt_succ_iff])

theorem sweep_bit (hw : 32 ≤ w) (z : ℕ) (hr : r < n) :
    (sweep n w z).testBit (r*w) = true ↔ live (item w z r) := by
  rw [sweep,Nat.testBit_and,Bool.and_eq_true,pass_bit hw z hr le_rfl,
    maximal_bit hw z hr,live,and_comm]

end ConductorDescent.NineMotion.Middle.Scan
