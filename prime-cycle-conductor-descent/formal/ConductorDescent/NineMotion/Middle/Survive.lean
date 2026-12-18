module

public import ConductorDescent.NineMotion.Middle.Crop
public import ConductorDescent.NineMotion.Middle.Options

/-!
# The simultaneous upper bounds

Start with every partner. Each successive direction can
remove partners. An empty set stays empty, so there are
no further tests at that point.
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

open Pairs

/-- Partner positions left after comparing the upper nine bits in k directions for target z. -/
@[expose] def block (i z : ℕ) : ℕ → ℕ
  | 0 => all i
  | k+1 =>
    let x := block i z k
    if x = 0 then 0 else x &&& within i k (cap z k >>> 9)

/-- Positions passing the initial test and all 28 comparisons of the upper nine bits. -/
@[expose] def passed (i z : ℕ) := if possible i z then block i z 28 else 0

theorem passed_bit {i r a : ℕ} {d : Site} {U V : Mask} (h : sorted i)
    (ha : a < length i) (hm : Match i r d (pick i a) U V) :
    (passed i (target r d.val U.card)).testBit (position a) = true := by
  have he (n : ℕ) (hn : n ≤ 28) :
      (block i (target r d.val U.card) n).testBit (position a) = true := by
    induction n with
    | zero => exact all_bit ha
    | succ n ih =>
      have hx := ih (by omega)
      have hz : block i (target r d.val U.card) n ≠ 0 := by
        intro hzero
        rw [hzero,Nat.zero_testBit] at hx
        contradiction
      rw [block,ite_eq_right hz,Nat.testBit_and,Bool.and_eq_true]
      exact ⟨hx,within_bit h hm.seed_lt hn ha (by
        rw [hm.read_cap hn,Int.toNat_of_nonneg (hm.spec_fit _ hn).1]
        exact hm.projected (frequency_ne hn))⟩
  rw [passed,hm.first_pass,ite_eq_left rfl]
  exact he 28 le_rfl

end ConductorDescent.NineMotion.Middle.Rows
