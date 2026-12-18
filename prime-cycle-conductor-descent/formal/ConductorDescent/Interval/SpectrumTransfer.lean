module

import ConductorDescent.Boundary.Slices
public import ConductorDescent.Interval.PrimeCounts
import ConductorDescent.Boundary.Trace
import ConductorDescent.Boundary.Roots

/-!
# Conjugating one factor in an integral character sum

The two alphabets have coprime orders. Prescribe a unit power on the
first while fixing the second by the Chinese remainder theorem. The
coefficients can have either sign.
-/

public section

namespace ConductorDescent.Interval.Spectrum

universe u

open Boundary Finset
open scoped Classical

variable {p ℓ : ℕ} {I : Type u} [Fintype I] {w z : I → ℂ}

private theorem transfer {k : ℕ} (hk : 0 < k) {a : I → ℂ}
    (ha : IsRow k a) (c : I → ℤ) (zero : ∑ i, (c i : ℂ) * a i = 0)
    {e : ℕ} (hc : e.Coprime k) : ∑ i, (c i : ℂ) * a i ^ e = 0 := by
  let : NeZero k := ⟨hk.ne'⟩
  have prim := root_primitive k hk.ne'
  choose j _ hj using fun i => prim.eq_pow_of_pow_eq_one (ha i)
  have src : ∑ i, (c i : ℂ) * root k ^ j i = 0 := by simpa only [hj] using zero
  have he := signed_power_sum_transfer prim (prim.pow_of_coprime e hc) j c src
  simp only [pow_right_comm (root k) e, hj] at he
  exact he

theorem power_first (pp : p.Prime) (hl : 0 < ℓ) (cop : p.Coprime ℓ)
    (hw : IsRow p w) (hz : IsRow ℓ z) (c : I → ℤ)
    (zero : ∑ i, (c i : ℂ) * (w i * z i) = 0)
    {e : ℕ} (pos : 0 < e) (lt : e < p) :
    ∑ i, (c i : ℂ) * (w i ^ e * z i) = 0 := by
  let t := Nat.chineseRemainder cop e 1
  have co := (pp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt pos lt)).symm
  have left : t.val ≡ e [MOD p] := t.property.1
  have right : t.val ≡ 1 [MOD ℓ] := t.property.2
  have unit := (Boundary.coprime_of_modEq left co).mul_right
    (Boundary.coprime_of_modEq right (Nat.coprime_one_left _))
  have letters : IsRow (p * ℓ) (fun i => w i * z i) := by
    intro i
    change (w i * z i) ^ (p * ℓ) = 1
    rw [mul_pow, pow_mul, hw, one_pow, one_mul, Nat.mul_comm, pow_mul, hz, one_pow]
  have van := transfer (Nat.mul_pos pp.pos hl) letters c zero unit
  simpa only [mul_pow, pow_eq_pow_of_modEq left (hw _),
    pow_eq_pow_of_modEq right (hz _), pow_one] using van

end ConductorDescent.Interval.Spectrum
