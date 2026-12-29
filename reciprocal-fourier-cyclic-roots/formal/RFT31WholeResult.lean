module

public import RFT31WholeFourteen
public import RFT31WholeTwenty
public import RFT31TurnResult

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Ternary

open CongruenceTorus CongruenceTorus.Indexed ThreePower ThreePower.Amplitude
open scoped Classical

/-- T3.1, ternary part through length 44, plus one simultaneous
bounded exponent for every dephased torsion mate, in either direction. -/
theorem all_ternary : ternaryBullet ∧ through44 :=
  ⟨qualitative (reduce_to_two order14 order20),reduce_to_two order14 order20⟩

/-- The reference exponent 3 does not bound the unknown alphabet. -/
theorem ternary_mates_bound (n : ℕ) [NeZero n] (hn : n ≤ 44)
    (A B : ZMod n → ℂ) (ha : ∀ j, A j ^ 3 = 1) (hb : ∀ j, B j ^ 3 = 1)
    (hm : ∀ h : ZMod n, h ≠ 0 → lag A h + lag B h = -2) :
    controlled (mateFibre A) 0 3 ∧ controlled (mateFibre B) 0 3 :=
  all_ternary.2 n hn A B ⟨by decide,ha⟩ ⟨by decide,hb⟩ hm

theorem published_multiplier {n : ℕ} (hn : 1 < n) :
    multiplier n 0 3 = primorial (2*n) := by
  rw [multiplier,boundPrime,Nat.add_zero]
  exact Nat.dvd_antisymm
    (Nat.lcm_dvd (Nat.prime_three.dvd_primorial_iff.mpr (by omega)) (dvd_refl _))
    (Nat.dvd_lcm_right _ _)

/-- One multiplier r for the entire row, not one per coordinate. -/
theorem ternary_exponent (n : ℕ) [NeZero n] (h1 : 1 < n) (hn : n ≤ 44)
    (A B : ZMod n → ℂ) (ha : ∀ j, A j ^ 3 = 1) (hb : ∀ j, B j ^ 3 = 1)
    (hm : ∀ h : ZMod n, h ≠ 0 → lag A h + lag B h = -2)
    (x : ZMod n → ℂ) (hx : x ∈ mateFibre A) :
    ∃ r : ℕ, 0 < r ∧ r ≤ 2^(n-1) ∧ ∀ j, x j ^ (primorial (2*n)*r) = 1 := by
  have he := ((ternary_mates_bound n hn A B ha hb hm).1.2 x hx).1
  rw [certificate,published_multiplier h1] at he
  exact he

end Legendre.Kary.Signed.Laurent.FourierNewton.Ternary
