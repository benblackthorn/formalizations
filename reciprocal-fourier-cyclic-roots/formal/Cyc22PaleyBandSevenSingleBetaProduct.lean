module

public import Cyc22PaleyBandSevenSingleBeta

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

/-- One plus the even wave sums at indices one and four. -/
@[expose] def axle (q : C22ProjectiveRoot) (s : F) :=
  1 + beta q s 1 + beta q s 4

/-- One minus the even wave sum at index two. -/
@[expose] def lever (q : C22ProjectiveRoot) (s : F) := 1 - beta q s 2

variable (q : C22ProjectiveRoot) {s : F}

theorem lever_id (hs : s ≠ 0) :
    lever q s = 2 + beta q s 1 + beta q s 4 + beta q s 1 * beta q s 4 := by
  have h := beta_mul q s 1 4
  rw [show (1 : F)+4 = 5 by ring,show (1 : F)-4 = -3 by ring,beta_neg] at h
  rw [lever,h]
  linear_combination -beta_sum q hs

theorem balance (hs : s ≠ 0) :
    beta q s 5 * lever q s + beta q s 3 * axle q s * (lever q s - 1) = 0 := by
  have hu := beta_sum q hs
  have h₁ := beta_mul q s 5 2
  have h₂ := beta_mul q s 3 2
  have h₃ := beta_mul q s 5 1
  have h₄ := beta_mul q s 5 4
  have h₅ := beta_mul q s 1 1
  have h₆ := beta_mul q s 1 4
  rw [show (5:F)+2 = -4 by decide,
    beta_neg,show (5:F)-2 = 3 by ring] at h₁
  rw [show (3:F)+2 = 5 by ring,show (3:F)-2 = 1 by ring] at h₂
  rw [show (5:F)+1 = -5 by decide,
    beta_neg,show (5:F)-1 = 4 by ring] at h₃
  rw [show (5:F)+4 = -2 by decide,
    beta_neg,show (5:F)-4 = 1 by ring] at h₄
  have hz : beta q s 0 = 2 := by
    rw [beta,neg_zero,zero_mul,capWave_zero]
    ring
  rw [show (1:F)+1 = 2 by ring,sub_self,hz] at h₅
  rw [show (1:F)+4 = 5 by ring,show (1:F)-4 = -3 by ring,beta_neg] at h₆
  rw [lever,axle]
  linear_combination -h₁ - (1 + beta q s 1 + beta q s 4)*h₂ -
    h₃ - h₄ - h₅ - h₆ - 2*hu

end Reciprocal

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
