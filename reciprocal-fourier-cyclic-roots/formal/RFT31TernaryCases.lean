module

import RFT31TernaryAttach
public import RFT31TernaryPrime
import RFT31TernaryLengths

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Ternary

open CongruenceTorus CongruenceTorus.Indexed ThreePower

variable {n : ℕ} [NeZero n] {ω : ℂ} {A B x : ZMod n → ℂ}

omit [NeZero n] in
theorem shapes (hn : 1 < n) (hb : n ≤ 44) (hc : n % 3 = 2) :
    SmallPrime n ∨ n = 14 ∨ n = 20 ∨ n = 26 ∨ n = 35 ∨ n = 38 ∨ n = 44 := by
  unfold SmallPrime
  omega

/-- The five remaining local facts are explicit inputs here. No
assumption at the other lengths, including a vacuous length, remains. -/
theorem reduce_to_five (h14 : atLength 14) (h20 : atLength 20)
    (h35 : atLength 35) (h38 : atLength 38) (h44 : atLength 44) : through44 := by
  apply symmetrize
  intro m inst hb
  by_cases he : m = 1
  · subst m
    exact singleton
  intro v w hv hw hp
  have hn : 1 < m := by have := NeZero.pos m; omega
  have h : atLength m := by
    rcases shapes hn hb (admissible hn hv hw hp) with h|h|h|h|h|h|h
    · exact simple h
    · subst m; exact h14
    · subst m; exact h20
    · subst m; exact length26
    · subst m; exact h35
    · subst m; exact h38
    · subst m; exact h44
  exact h v w hv hw hp

end Legendre.Kary.Signed.Laurent.FourierNewton.Ternary
