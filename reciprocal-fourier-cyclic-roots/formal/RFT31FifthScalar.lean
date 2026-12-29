module

public import RFT31FifthStatement
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth

open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open ThreePower.Circle ThreePower.Circle.Finite29.Dephase

variable {z c d : ℂ} {e k : ℤ} {f g : ℂ → ℂ}

theorem nested (z : ℂ) (k : ℤ) (m : ℕ) :
    (z ^ k) ^ m = z ^ (k * (m : ℤ)) := by
  rw [zpow_mul, zpow_natCast]

theorem flipped (z : ℂ) (k : ℤ) (m : ℕ) :
    (z ^ k) ^ m = (z ^ m) ^ k := by
  rw [nested, zpow_mul', zpow_natCast]

theorem twice {m : ℕ} (h : c ^ m = 1) : c ^ (m * 2) = 1 := by
  rw [pow_mul, h, one_pow]

theorem determine (hz : IsPrimitiveRoot z 5)
    (hc : c ^ 12 = 1) (hd : d ^ 12 = 1)
    (he : -2 ≤ e) (he' : e ≤ 2) (hk : -2 ≤ k) (hk' : k ≤ 2)
    (h : c * z ^ e = d * z ^ k) : e = k ∧ c = d := by
  have hn := hz.ne_zero (by decide)
  have hs := congrArg (fun x : ℂ => x ^ 12) h
  change (c * z ^ e) ^ 12 = (d * z ^ k) ^ 12 at hs
  rw [mul_pow, mul_pow, hc, hd, one_mul, one_mul, nested, nested] at hs
  have hv : (5 : ℤ) ∣ e * (12 : ℤ) - k * 12 := by
    apply (hz.zpow_eq_one_iff_dvd _).mp
    rw [zpow_sub₀ hn]
    have hs' : z ^ (e * (12 : ℤ)) = z ^ (k * (12 : ℤ)) := hs
    rw [hs', div_self (zpow_ne_zero _ hn)]
  have heq : e = k := by omega
  subst k
  exact ⟨rfl, mul_right_cancel₀ (zpow_ne_zero _ hn) h⟩

theorem readScalar (hz : IsPrimitiveRoot z 5)
    (hf : monomial 12 f) (hg : monomial 12 g) (h : f z = g z) :
    ∀ t : ℂ, ‖t‖ = 1 → f t = g t := by
  have hu := Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one (by decide)
  obtain ⟨c,e,hc,hl,hr,hf⟩ := hf
  obtain ⟨d,k,hd,hk,hk',hg⟩ := hg
  rw [hf z hu, hg z hu] at h
  obtain ⟨rfl,rfl⟩ := determine hz hc hd hl hr hk hk' h
  intro t ht
  rw [hf t ht, hg t ht]

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth
