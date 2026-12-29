module

public import RFT31PacketOccur

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29

variable {w : ℕ × ℕ} {m h : ℕ}

theorem passed (hw : through w m = true) (hp : 0 < h) (hh : h ≤ m) :
    checks w h = true := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [through, Bool.and_eq_true] at hw
    by_cases e : h = m+1
    · exact e.symm ▸ hw.1
    · exact ih hw.2 (by omega)

theorem copies (hw : checks w h = true) : ∀ j < 15,
    tally w h j = repeatFirst (joint w h) j := by
  have he : joint w h = code 15 (repeatFirst (joint w h)) := beq_iff_eq.mp hw
  exact no_carry (fun j _ => tally_lt w h j)
    (fun _ _ => Nat.mod_lt _ (by decide : 0 < 64)) ((exact_total w h).trans he)

theorem blocks (hw : checks w h = true) (i : ℕ) (hi : i < 5) :
    tally w h (3*i) = tally w h (3*i+1) ∧ tally w h (3*i) = tally w h (3*i+2) := by
  have he := copies hw
  rw [he (3*i) (by omega), he (3*i+1) (by omega), he (3*i+2) (by omega)]
  have h1 : (3*i)/3 = (3*i+1)/3 := by omega
  have h2 : (3*i)/3 = (3*i+2)/3 := by omega
  simp [repeatFirst, ← h1, ← h2]

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29
