module

public import RFT31RigidLifts
public import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P17

open RigidTrace

/-- Preserve all powers of order dividing 6m. The parity in the right-hand
congruence must also be preserved; a lift modulo 13 alone would not suffice. -/
theorem lift_indices {m t : ℕ} (hd : ¬ 13 ∣ m) (ht : t < 13) (hne : t ≠ 0) :
    ∃ r : ℕ, r.Coprime (6 * m * 13) ∧ r ≡ 1 [MOD 6 * m] ∧ r ≡ powerIndex t [MOD 26] := by
  have hp : Nat.Prime 13 := by decide
  have hc : (6 * m).Coprime 13 :=
    (hp.coprime_iff_not_dvd.mpr (hp.not_dvd_mul (by decide) hd)).symm
  obtain ⟨r, hr, hs⟩ := Nat.chineseRemainder hc 1 (powerIndex t)
  obtain ⟨hcop, _, hodd, _⟩ := lift_unit ht hne
  refine ⟨r, ?_, hr, ?_⟩
  · refine Nat.coprime_mul_iff_right.mpr ⟨?_, ?_⟩
    · rw [Nat.coprime_iff_gcd_eq_one, hr.gcd_eq, Nat.gcd_one_left]
    · rw [Nat.coprime_iff_gcd_eq_one, hs.gcd_eq]
      exact Nat.coprime_iff_gcd_eq_one.mp (hcop.of_dvd_right (by decide : 13 ∣ 234))
  · have h₂ : 2 ∣ 6 * m := (show 2 ∣ 6 by decide).trans (dvd_mul_right _ _)
    have he : 1 ≡ powerIndex t [MOD 2] := hodd.symm
    exact (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 2 13)).mp
      ⟨(hr.of_dvd h₂).trans he, hs⟩

theorem powers_congruent {x : ℂ} {n r s : ℕ} (hx : x ^ n = 1) (h : r ≡ s [MOD n]) :
    x ^ r = x ^ s := by
  have he : r % n = s % n := h
  rw [← periodic_power hx r, ← periodic_power hx s, he]

theorem transported {n : ℕ} [NeZero n] {χ x : ℂ} (hχ : IsPrimitiveRoot χ n)
    (hx : x ^ n = 1) (r : ℕ) : Carries χ (χ ^ r) x (x ^ r) := by
  obtain ⟨i, _, he⟩ := hχ.eq_pow_of_pow_eq_one hx
  rw [← he, exchange χ i r]
  exact (Carries.generator χ (χ ^ r)).pow i

theorem fixed {m r : ℕ} [NeZero (6 * m * 13)] {χ x : ℂ}
    (hχ : IsPrimitiveRoot χ (6 * m * 13)) (hx : x ^ (6 * m) = 1)
    (h : r ≡ 1 [MOD 6 * m]) : Carries χ (χ ^ r) x x := by
  have hn : x ^ (6 * m * 13) = 1 := by rw [pow_mul, hx, one_pow]
  have hxy := transported hχ hn r
  rwa [powers_congruent hx h, pow_one] at hxy

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P17
