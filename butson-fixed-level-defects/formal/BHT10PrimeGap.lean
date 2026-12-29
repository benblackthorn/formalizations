module

public import BHT10OrbitGamma
public import BHT10PrimeRational

public section

/- Pair off the positive even and following odd exponents.
   Keep gcd(0,m) = m, rather than bounding that term by two. -/
noncomputable section

namespace BHT10

open Physical Fourier Rational

private theorem gcd_positive (i m : ℕ) (hm : 0 < m) : 0 < Nat.gcd i m := by
  apply Nat.pos_of_ne_zero
  intro e
  obtain ⟨n,hn⟩ := Nat.gcd_dvd_right i m
  rw [e, zero_mul] at hn
  omega

private theorem twins (m : ℕ) (hm : 0 < m) (he : 2 ∣ m) (i : ℕ) :
    3 ≤ Nat.gcd (2*i) m + Nat.gcd (2*i+1) m := by
  have evenTwo : 2 ∣ 2*i := ⟨i,rfl⟩
  have h₁ := Nat.le_of_dvd (gcd_positive (2*i) m hm)
    (Nat.dvd_gcd evenTwo he)
  have h₂ := gcd_positive (2*i+1) m hm
  omega

private theorem paired_lower (m : ℕ) (hm : 0 < m) (he : 2 ∣ m) (k : ℕ) :
    m + 1 + 3*k ≤ ∑ i ∈ Finset.range (2*(k+1)), Nat.gcd i m := by
  induction k with
  | zero =>
    change m+1+3*0 ≤ ∑ i ∈ Finset.range 2, Nat.gcd i m
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    simp
  | succ k ih =>
    rw [show 2*(k.succ+1) = 2*(k+1)+1+1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ]
    have h := twins m hm he (k+1)
    omega

theorem gamma_floor (p : ℕ) [Fact p.Prime] (hp : 2 < p) :
    5*(p-1) ≤ 2*gamma (p-1) + 4 := by
  have h := weight_mul (-1 : (ZMod p)ˣ)
  rw [neg_order (oddPrime hp), ZMod.card_units] at h
  obtain ⟨k,hk⟩ : ∃ k : ℕ, p-1 = 2*(k+1) := ⟨(p-1)/2-1, by omega⟩
  have z := paired_lower (p-1) (by omega) ⟨k+1,hk⟩ k
  rw [← hk] at z
  unfold gamma
  omega

theorem gap (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    2*p-5 ≤ Module.finrank ℝ (full p) - Module.finrank ℚ (physical p) := by
  have odd : 2 < p := by omega
  rw [real_inversion p odd, rational_inversion p hp]
  have h := gamma_floor p odd
  omega

end BHT10
