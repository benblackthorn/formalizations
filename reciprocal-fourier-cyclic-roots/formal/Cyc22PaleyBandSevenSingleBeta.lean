module

public import Cyc22PaleyBandSevenSingleGauss

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace Single

open SevenField

namespace Factor

namespace Reciprocal

/-- Sum of waves at opposite multiples of the chosen step. -/
@[expose] def beta (q : C22ProjectiveRoot) (s t : F) :=
  capWave q (t*s) + capWave q ((-t)*s)

theorem beta_neg (q : C22ProjectiveRoot) (s t : F) :
    beta q s (-t) = beta q s t := by
  rw [beta,neg_neg,add_comm]; rfl

theorem beta_mul (q : C22ProjectiveRoot) (s i j : F) :
    beta q s i * beta q s j = beta q s (i+j) + beta q s (i-j) := by
  have he (a b : F) :
      capWave q ((a+b)*s) = capWave q (a*s) * capWave q (b*s) := by
    rw [add_mul,capWave_add]
  unfold beta
  rw [show -(i+j) = -i + -j by ring,show -(i-j) = -i+j by ring,sub_eq_add_neg]
  simp only [he]
  ring

theorem beta_pow (q : C22ProjectiveRoot) (s : F) (n m : ℕ) (h : n+m = 11) :
    beta q s (n : F) = capWave q s ^ n + capWave q s ^ m := by
  have he : (n : F)+(m : F) = 0 := by
    rw [← Nat.cast_add,h]
    exact ZMod.natCast_self 11
  rw [beta,← eq_neg_of_add_eq_zero_right he,tone_pow,tone_pow]

theorem beta_sum (q : C22ProjectiveRoot) {s : F} (hs : s ≠ 0) :
    beta q s 1 + beta q s 2 + beta q s 3 + beta q s 4 + beta q s 5 = -1 := by
  have h := tone_sum q hs
  unfold elevenSum at h
  change beta q s ((1 : ℕ) : F) + beta q s ((2 : ℕ) : F) +
    beta q s ((3 : ℕ) : F) + beta q s ((4 : ℕ) : F) + beta q s ((5 : ℕ) : F) = -1
  rw [beta_pow q s 1 10 rfl,beta_pow q s 2 9 rfl,beta_pow q s 3 8 rfl,
    beta_pow q s 4 7 rfl,beta_pow q s 5 6 rfl]
  linear_combination h

end Reciprocal

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
