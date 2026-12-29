module

public import RFT31A31Evaluate

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot

open CyclotomicBank OddBanks

/-- In the unshifted case the coefficient of the scalar is at 0.
We compare the actual bank modulo a common additive offset. -/
theorem at_one31 {η : ℂ} (hy : IsPrimitiveRoot η 13) (R : ℚ) (m n : Six)
    {c : ℚ} (hc : c ≠ 0) :
    value η (lhs R n) ≠ value η (odd m) - c • (1 : ℂ) := by
  intro e
  have eq : value η (lhs R n) = value η (fun i => odd m i - spike c i) := by
    rw [sub_value, spike_value]
    exact e
  have h := bank_compare hy eq
  have p : R - n.a - (m.a - 0) = 0 - (0 - c) := h 1
  have q : R + n.a - (-m.a - 0) = 0 - (0 - c) := h 12
  have r : -R - n.b - (m.b - 0) = 0 - (0 - c) := h 2
  have s : -R + n.b - (-m.b - 0) = 0 - (0 - c) := h 11
  apply hc
  linarith only [p,q,r,s]

/-- When Y=1 the coefficient bank must still use a primitive η.
In that case take b=1; otherwise take b=k. -/
@[expose] def anchor31 (k : Slot) : Slot := if k = 0 then 1 else k

theorem anchor_ne (k : Slot) : anchor31 k ≠ 0 := by
  by_cases h : k = 0 <;> simp [anchor31,h]

theorem both_ends31 {ω : ℂ} (hω : IsPrimitiveRoot ω 26)
    (S : Mask) (tgt : ℤ) (hs : 0 < S.card) (hl : S.card < 26)
    (k : Slot) (ε j : Bool) :
    let b := anchor31 k
    let η := eta31 ω b
    let m := odd (mu31 (oddBits S b))
    let c := lhs (paley S b) (nu31 (oddBits S b))
    (ω^2)^k.val * (scalar31 (sign ε) * value η c) ≠
      value η m - cut S tgt j • (1 : ℂ) := by
  have hy := primitive_eta hω (anchor_ne k)
  dsimp only
  rw [← evaluate_c_one S (anchor31 k) hy.pow_eq_one,
    evaluate_c S (anchor31 k) hy.pow_eq_one (sign ε)]
  by_cases hk : k = 0
  · have ey : (ω^2)^k.val = 1 := by rw [hk]; exact pow_zero _
    rw [ey, one_mul]
    exact at_one31 hy _ _ _ (cut_ne S tgt hs hl j)
  · have ey : (ω^2)^k.val = eta31 ω (anchor31 k) := by
      simp only [eta31, anchor31, ite_eq_right hk]
    rw [ey]
    exact last_A31 hy S tgt hs hl (anchor31 k) ε j

end RFT31.OriginalSix.Pilot
