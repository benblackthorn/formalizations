module

import Cyc22EraseSplitPower
public import Cyc22PaleyBandSevenSinglePair

public section

open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Quartic (fermat)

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

variable {A B C : F}

/-- Cubic coefficient of the degree-seven complementary polynomial. -/
abbrev d (A C : F) := A^2-C
/-- Quadratic coefficient of the degree-seven complementary polynomial. -/
abbrev e (A B : F) := 2*A*B
/-- Linear coefficient of the degree-seven complementary polynomial. -/
abbrev f (A B C : F) := 2*A*C+B^2-A^3
/-- Constant coefficient of the degree-seven complementary polynomial. -/
abbrev g (A B C : F) := 2*B*C-3*A^2*B

/-- Monic degree-seven polynomial with coefficients built from the quartic data. -/
@[expose] def coform (A B C x : F) : F :=
  x^7-A*x^5-B*x^4+d A C*x^3+e A B*x^2+f A B C*x+g A B C

/-- Coefficients below degree four in P Q − X¹¹ + X. -/
theorem coform_low (h : Signature A B C) :
    A*f A B C + B*e A B + C*d A C = 0 ∧
    A*g A B C + B*f A B C + C*e A B = 0 ∧
    B*g A B C + C*f A B C + 1 = 0 ∧ C*g A B C = 0 := by
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide

theorem complement_product (h : Signature A B C) (x : F) :
    weight A B C x * coform A B C x = x^11-x := by
  obtain ⟨h₃,h₂,h₁,h₀⟩ := coform_low h
  unfold weight coform
  simp only [d,e,f,g] at h₃ h₂ h₁ h₀ ⊢
  linear_combination x^3*h₃ + x^2*h₂ + x*h₁ + h₀

theorem site_outside (h : Signature A B C) {x : F} (hx : weight A B C x ≠ 0) :
    coform A B C x = 0 := by
  have ht := complement_product h x
  rw [fermat,sub_self] at ht
  exact (mul_eq_zero.mp ht).resolve_left hx

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
