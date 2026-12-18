module

public import ConductorDescent.SmallNorm.PrimeSlices
import ConductorDescent.SmallNorm.SliceEnergy
import ConductorDescent.Boundary.Roots

/-!
# Energy in a specified decomposition

For repeated primes we can sample every relative frequency, including
zero. At a simple prime the Chinese remainder theorem gives just the
nonzero frequencies. Neither argument chooses new coefficients.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary

variable {r m : ℕ} {η : ℂ} {c : Fin r → ℂ}

/-- All frequencies and the resulting second moment in the repeated case. -/
theorem repeated_values (hr : 0 < r) (hm : 0 < m) (hd : r ∣ m)
    (hc : ∀ i, c i ∈ AddSubgroup.closure (roots m)) (hη : η ∈ roots (r * m))
    (hβ : IsPrimitiveRoot (η ^ m) r) (two : wave c η * star (wave c η) = 2) :
    let d := fun i : Fin r => c i * η ^ i.val
    (∀ t : ℕ, wave d ((η ^ m) ^ t) * star (wave d ((η ^ m) ^ t)) = 2) ∧
      (∑ i, c i * star (c i)) = 2 := by
  intro d
  have hk := Nat.mul_pos hr hm
  have powers (t : ℕ) :
      wave d ((η ^ m) ^ t) * star (wave d ((η ^ m) ^ t)) = 2 := by
    have fixed : 1 + m * t ≡ 1 [MOD m] := by
      change (1 + m * t) % m = 1 % m
      simp [Nat.mul_comm m t]
    have cop : (1 + m * t).Coprime m := fixed.gcd_eq.trans (Nat.gcd_one_left _)
    have unit := (Nat.Coprime.of_dvd_right hd cop).mul_right cop
    have eq : wave d ((η ^ m) ^ t) = wave c (η ^ (1 + m * t)) := by
      simp only [wave, d, pow_add, pow_one, pow_mul, mul_pow, mul_assoc]
    rw [eq]
    exact move_two hk hc hη two unit fixed
  refine ⟨powers, ?_⟩
  have e (i) : d i * star (d i) = c i * star (c i) := by
    have hl : IsLetter (r * m) (η ^ i.val) := letter_pow hη
    dsimp only [d]
    rw [star_mul', mul_mul_mul_comm, star_eq_inv hk.ne' hl,
      mul_inv_cancel₀ (letter_ne_zero hk.ne' hl), mul_one]
  simpa only [e] using repeated_energy hr hβ powers

/-- The powers fixing the coefficients include every nonzero frequency at a simple prime. -/
theorem simple_values (hr : r.Prime) (hm : 0 < m) (cop : r.Coprime m)
    (hc : ∀ i, c i ∈ AddSubgroup.closure (roots m)) (hη : η ^ r = 1)
    (two : wave c η * star (wave c η) = 2) :
    ∀ t : ℕ, 0 < t → t < r → wave c (η ^ t) * star (wave c (η ^ t)) = 2 := by
  intro t ht lt
  let u := Nat.chineseRemainder cop.symm 1 t
  have cm : u.val.Coprime m := u.property.1.gcd_eq.trans (Nat.gcd_one_left _)
  have ct := (hr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ht lt)).symm
  have cr : u.val.Coprime r := u.property.2.gcd_eq.trans ct
  have letter := letter_of_dvd (Nat.dvd_mul_right r m) hη
  have e := move_two (Nat.mul_pos hr.pos hm) hc letter two (cr.mul_right cm) u.property.1
  rwa [pow_eq_pow_of_modEq u.property.2 hη] at e

end ConductorDescent.SmallNorm
