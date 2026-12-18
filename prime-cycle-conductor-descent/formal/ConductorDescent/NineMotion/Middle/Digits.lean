module

public import ConductorDescent.NineMotion.Middle.Endpoints

/-!
# An interval in base eight

At a fixed digit, use the two endpoint digits if their higher
digits agree. Otherwise use zero and seven. This bound applies
to every integer in the interval, including the endpoints.
-/

public section

namespace ConductorDescent.NineMotion.Middle.Panel

open Lanes Search Pentagon.Binary

/-- The base-eight digit at position i. -/
@[expose] def digit (u i : ℕ) := piece u (shift i) 3
/-- The prefix above digit i. -/
@[expose] def higher (u i : ℕ) := u / 2^(shift i+3)
/-- For ordered endpoints, the digits above i agree at both ends. -/
@[expose] def fixed (l u i : ℕ) : Prop := higher u i ≤ higher l i
instance (l u i : ℕ) : Decidable (fixed l u i) := by unfold fixed; infer_instance

/-- Lower bound for digit i between the two endpoints. -/
@[expose] def low (l u i : ℕ) := if fixed l u i then digit l i else 0
/-- Upper bound for digit i between the two endpoints. -/
@[expose] def high (l u i : ℕ) := if fixed l u i then digit u i else 7

variable {a l s u : ℕ} {z : Packet}

theorem shift_le (i : ℕ) : shift i+3 ≤ 42 := by unfold shift; omega

theorem digit_lt (u i : ℕ) : digit u i < 8 := piece_lt u (shift i) 3

theorem small_digits (l u i : ℕ) : low l u i ≤ 7 ∧ high l u i ≤ 7 := by
  rw [low,high]
  have := digit_lt l i
  have := digit_lt u i
  split <;> omega

private theorem divide (u i : ℕ) : u / 2^shift i = digit u i + 8*higher u i := by
  rw [higher,pow_add,← Nat.div_div_eq_div_mul,digit,piece,Nat.shiftRight_eq_div_pow]
  exact (Nat.mod_add_div _ (2^3)).symm

theorem digits (hl : l ≤ s) (hu : s ≤ u) (i : ℕ) :
    low l u i ≤ digit s i ∧ digit s i ≤ high l u i := by
  rw [low,high]
  split
  · rename_i h
    have h1 := Nat.div_le_div_right hl (c := 2^shift i)
    have h2 := Nat.div_le_div_right hu (c := 2^shift i)
    rw [divide l,divide s] at h1
    rw [divide s,divide u] at h2
    have h3 : higher l i ≤ higher s i := Nat.div_le_div_right hl
    have h4 : higher s i ≤ higher u i := Nat.div_le_div_right hu
    unfold fixed at h
    omega
  have := digit_lt s i
  omega

private theorem heads (hu : u < limit) (i : ℕ) :
    piece u (shift i+3) (42-(shift i+3)) = higher u i := by
  rw [piece,Nat.shiftRight_eq_div_pow,higher]
  apply Nat.mod_eq_of_lt
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),← pow_add,Nat.sub_add_cancel (shift_le i)]
  exact hu

private theorem part {n x : ℕ} {f : ℕ → ℕ} (h : (x : ℤ) = word n width (fun i => f i))
    (hf : ∀ i, f i < limit) (b k : ℕ) (hk : b+k ≤ width) :
    (cut n width x b k : ℤ) = word n width (fun r => piece (f r) b k) := by
  rw [cut_word (by decide) _ _ (by omega)]
  apply word_congr
  intro r hr
  rw [← read_full h hf hr,slice_cell _ hk]

theorem bottom (hn : 0 < rows z) (ha : a < limit) (i : ℕ) :
    (cut (rows z) width (lower z a) (shift i) 3 : ℤ) =
      word (rows z) width (fun r => digit (left z a r) i) :=
  part (lower_word hn ha) (left_lt _ ha) _ _ ((shift_le i).trans (by decide))

theorem top (z : Packet) (i : ℕ) :
    (cut (rows z) width (upper z) (shift i) 3 : ℤ) =
      word (rows z) width (fun r => digit (right z r) i) :=
  part (upper_word z) (right_lt z) _ _ ((shift_le i).trans (by decide))

theorem same_word (hn : 0 < rows z) (ha : a < limit) (i : ℕ) :
    (same z a i : ℤ) = word (rows z) width
      (flag (fun r => decide (fixed (left z a r) (right z r) i))) := by
  have hk : shift i + 3 + (42-(shift i+3)) ≤ width := by unfold width; have := shift_le i; omega
  simp only [same,part (lower_word hn ha) (left_lt _ ha) _ _ hk,
    part (upper_word z) (right_lt z) _ _ hk,heads (left_lt z ha _),heads (right_lt z _),minus]
  rw [sign_word (by decide)]
  · simp only [fixed,sub_nonneg,Int.ofNat_le]
  intro j _
  have h1 : higher (left z a j) i < limit := (Nat.div_le_self _ _).trans_lt (left_lt _ ha _)
  have h2 : higher (right z j) i < limit := (Nat.div_le_self _ _).trans_lt (right_lt _ _)
  unfold limit at h1 h2
  unfold width
  dsimp
  omega

end ConductorDescent.NineMotion.Middle.Panel
