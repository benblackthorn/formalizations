module

public import ConductorDescent.NineMotion.Middle.Rates

/-!
# Choosing the extremal digit

At a nonnegative price the upper endpoint is decisive. At a
negative price use the lower endpoint. The shifted coefficient
is the absolute skew part plus twice the chosen digit.
-/

public section

namespace ConductorDescent.NineMotion.Middle.Panel

open Lanes Search

variable {z : Packet} {r i a : ℕ}

/-- Upper bound for digit i in interval r. -/
@[expose] def upperDigit (z : Packet) (a r i : ℕ) := high (left z a r) (right z r) i

/-- Lower bound for digit i in interval r. -/
@[expose] def lowerDigit (z : Packet) (a r i : ℕ) := low (left z a r) (right z r) i

/-- Choose the upper digit at a nonnegative price and the lower digit otherwise. -/
@[expose] def chosen (z : Packet) (a r i : ℕ) : ℤ :=
  if bias z r ≤ rate (force z r) i then (upperDigit z a r i : ℤ) else lowerDigit z a r i

/-- Extremal symmetric coordinate for the given skew coefficient and price. -/
@[expose] def extremum (z : Packet) (a r i : ℕ) : ℤ :=
  |slope (keyAt z r) i| + 2*chosen z a r i

theorem extremum_bound (z : Packet) (a r i : ℕ) :
    0 ≤ extremum z a r i ∧ extremum z a r i ≤ 16 := by
  have := slope_abs (keyAt z r) i
  have := abs_nonneg (slope (keyAt z r) i)
  have := small_digits (left z a r) (right z r) i
  simp only [extremum,chosen,upperDigit,lowerDigit]
  split <;> omega

private def up (z : Packet) (i r : ℕ) : Bool := decide (0 ≤ price z r i)

private abbrev span (z : Packet) (a i r : ℕ) : ℤ :=
  (digit (right z r) i : ℤ) - digit (left z a r) i

private abbrev change (z : Packet) (a i r : ℕ) : ℤ :=
  digit (left z a r) i + (if up z i r then span z a i r else 0) - 7*flag (up z i) r

private theorem room_span (z : Packet) (a i : ℕ) :
    room (rows z) width (span z a i) := by
  intro j _
  have := digit_lt (right z j) i
  have := digit_lt (left z a j) i
  unfold width span
  omega

private theorem room_change (z : Packet) (a i : ℕ) :
    room (rows z) width (change z a i) := by
  intro j _
  have := digit_lt (right z j) i
  have := digit_lt (left z a j) i
  simp only [width,change,span,flag]
  split <;> omega

theorem pick_word (hn : 0 < rows z) (ha : a < limit) (hi : i < 14) :
    pick z a i = word (rows z) width (fun r => chosen z a r i) := by
  have hf : (signs (rows z) width (rateColumn z i) : ℤ) =
      word (rows z) width (flag (up z i)) := by
    rw [price_word,
      sign_word (by decide) (price_fits z hi)]
    rfl
  simp only [pick,bottom hn ha,top]
  rw [minus,gated_word (by decide) (room_span z a i) hf,hf,times,plus,minus,
    gated_word (by decide) (room_change z a i) (same_word hn ha i),plus]
  apply word_congr
  intro r _
  simp only [change,up,span,flag,decide_eq_true_eq,price,sub_nonneg,chosen,upperDigit,
    lowerDigit,high,low]
  split_ifs <;> omega

theorem extremum_word (hn : 0 < rows z) (ha : a < limit) (hi : i < 14) :
    Scan.sizes (rows z) width (keys z) i + 2*pick z a i =
      word (rows z) width (fun r => extremum z a r i) := by
  rw [Scan.sizes_word (by decide) _ hi,pick_word hn ha hi,times,plus]
  rfl

end ConductorDescent.NineMotion.Middle.Panel
