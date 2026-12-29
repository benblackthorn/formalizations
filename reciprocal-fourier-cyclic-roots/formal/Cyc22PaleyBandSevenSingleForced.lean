module

import Cyc22RestNonsquare
public import Cyc22PaleyBandSevenSingleTriple

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble
  renaming tenth_power → tenth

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

variable {A B C p q r : F} {N : Keys}

theorem forced_pair_sum (hs : Signature A B C) (m : N.card = 3) (hn : ∀ x ∈ N, weight A B C x ≠ 0)
    (h₀ : mu A B C N 0 = 0) (h₂ : mu A B C N 2 = 0)
    (h₃ : 2*mu A B C N 3 + 5*A*mu A B C N 1 = 0) :
    ∃ p r, zeroTrace A B C p (8*A) r = 0 ∧ twoTrace A B C p (8*A) r = 0 ∧
      DividesCoform A B C p (8*A) r := by
  have h₁ : mu A B C N 1 ≠ 0 := fun h => live (.inr m) hn h₀ h h₂
  obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := Finset.card_eq_three.mp m
  have hq : x*y+x*z+y*z = 8*A := by
    apply mul_left_cancel₀ (show (2 : F) ≠ 0 by decide)
    apply mul_right_cancel₀ h₁
    have hr := trace_recur (A := A) (B := B) (C := C) hxy hxz hyz
    rw [h₀,h₂,mul_zero,mul_zero,sub_zero,sub_zero] at hr
    have char11 : (11 : F) = 0 := by decide
    linear_combination 2*hr - h₃ -
      A*mu A B C {x,y,z} 1*char11
  rw [trace_zero hxy hxz hyz,hq] at h₀
  rw [trace_two hxy hxz hyz,hq] at h₂
  refine ⟨x+y+z,x*y*z,h₀,h₂,?_⟩
  rw [← hq]
  exact triple_divides hs hxy hxz hyz hn

/-- Quartic expression in the displacement parameter. -/
@[expose] def offset (A B C p : F) := p^4+2*A*p^2+2*A^2+B*p+3*C

/-- Ninth-power multiple of the quartic displacement expression. -/
@[expose] def forced (A B C p : F) := 8*p^9*offset A B C p

theorem scalar_product (h : zeroTrace A B C p (8*A) r = 0) :
    offset A B C p + 4*p*r = 0 := by
  simp only [zeroTrace,s4,s2] at h
  unfold offset
  have char11 : (11 : F) = 0 := by decide
  linear_combination h + (3*A*p^2-10*A^2)*char11

theorem unique_product (hs : Signature A B C) (h : zeroTrace A B C p (8*A) r = 0) :
    p ≠ 0 ∧ r = forced A B C p := by
  have ht := scalar_product h
  have hp : p ≠ 0 := by
    intro he
    rw [he,mul_zero,zero_mul,add_zero] at ht
    have hh : offset A B C 0 ≠ 0 := by
      rcases hs with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide
    exact hh ht
  refine ⟨hp,?_⟩
  apply mul_left_cancel₀ (mul_ne_zero (show (4:F) ≠ 0 by decide) hp)
  unfold forced
  have char11 : (11 : F) = 0 := by decide
  linear_combination ht - 32*offset A B C p*tenth hp -
    3*offset A B C p*char11

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
