module

public import ConductorDescent.Applications.AngleTests

/-!
# Two ranges excluding a wrap around 125

In the first range the sum of four absolute values is at most
124. In the second range even three large terms with one small
term have total absolute value at most 112. Four large terms
cannot add up to 125 with either sign.
-/

public section

namespace ConductorDescent.AngleTests

private theorem gap {a b c d : ℤ}
    (ha : a.natAbs ≤ 13 ∨ 32 ≤ a.natAbs ∧ a.natAbs ≤ 33)
    (hb : b.natAbs ≤ 13 ∨ 32 ≤ b.natAbs ∧ b.natAbs ≤ 33)
    (hc : c.natAbs ≤ 13 ∨ 32 ≤ c.natAbs ∧ c.natAbs ≤ 33)
    (hd : d.natAbs ≤ 13 ∨ 32 ≤ d.natAbs ∧ d.natAbs ≤ 33)
    (he : 125 ∣ (a - b) - (c - d)) : a - b = c - d := by
  omega

theorem no_wrap {k : ℕ} {a b c d : ℤ}
    (ha : allowed k a.natAbs = true) (hb : allowed k b.natAbs = true)
    (hc : allowed k c.natAbs = true) (hd : allowed k d.natAbs = true)
    (he : 125 ∣ (a - b) - (c - d)) : a - b = c - d := by
  by_cases h : k < 33
  · simp only [allowed, ite_eq_left h, decide_eq_true_eq] at ha hb hc hd
    omega
  simp only [allowed, ite_eq_right h, decide_eq_true_eq] at ha hb hc hd
  exact gap ha hb hc hd he

end ConductorDescent.AngleTests
