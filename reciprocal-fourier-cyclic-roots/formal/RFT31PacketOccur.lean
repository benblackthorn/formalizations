module

public import RFT31PacketRadix

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29

variable {w : ℕ × ℕ} {m h : ℕ}

/-- Histogram of the first entries of the bin sequence. -/
@[expose] def counts (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => fun _ => 0
  | m+1 => plus (counts f m) (single (f m))

/-- Combined lag histogram with two extra contributions at index six. -/
abbrev tally (w : ℕ × ℕ) (h : ℕ) :=
  plus (plus (plus (counts (bin w.1 h) 26) (counts (bin w.2 h) 26))
    (single 6)) (single 6)

theorem lift_lt (p j : ℕ) : liftHeight p j < 3 := by
  have := Nat.mod_lt (p / 9 ^ j) (by decide : 0 < 9)
  unfold liftHeight
  omega

theorem tone_lt (p j : ℕ) : tone p j < 3 := Nat.mod_lt _ (by decide)

theorem bin_lt (p h j : ℕ) : bin p h j < 15 := by
  have := lift_lt p ((j+h) % 26)
  dsimp only [bin]
  omega

theorem single_le (k j : ℕ) : single k j ≤ 1 := by unfold single; split <;> omega

theorem counts_le (f : ℕ → ℕ) (m j : ℕ) : counts f m j ≤ m := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih => exact Nat.add_le_add ih (single_le _ _)

theorem tally_lt (w : ℕ × ℕ) (h j : ℕ) : tally w h j < 64 := by
  have hv := counts_le (bin w.1 h) 26 j
  have hx := counts_le (bin w.2 h) 26 j
  have hu := single_le 6 j
  unfold tally plus
  omega

theorem encode (f : ℕ → ℕ) (hf : ∀ j, f j < 15) (m : ℕ) :
    code 15 (counts f m) = pack f m := by
  induction m with
  | zero => exact zero_code 15
  | succ m ih =>
    change code 15 (plus (counts f m) (single (f m))) = pack f m + 64 ^ f m
    rw [add_code, ih, single_code (hf m)]

theorem exact_total (w : ℕ × ℕ) (h : ℕ) : code 15 (tally w h) = joint w h := by
  unfold tally joint
  rw [add_code, add_code, add_code, encode _ (bin_lt w.1 h),
    encode _ (bin_lt w.2 h), single_code (by decide : 6 < 15)]

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29
