module

public import Cyc22PaleyBandSevenSingleEuclid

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

/-- The sole normalized offset shape, obtained by factorization. -/
@[expose] def centralThree : Keys := {0,5,-5}

theorem central_factor {N : Keys} (h : SignCubic N 0 8 0) : N = centralThree := by
  ext x
  rw [h x,show x^3-0*x^2+8*x-0 = x*(x-5)*(x+5) by
    have char11 : (11 : F) = 0 := by decide
    linear_combination 3*x*char11]
  simp only [centralThree,Finset.mem_insert,Finset.mem_singleton,mul_eq_zero,
    sub_eq_zero,add_eq_zero_iff_eq_neg,or_assoc]

variable {A B C p q r : F} {N : Keys}

theorem offset_unique (hs : Signature A B C) (g : SignCubic N p q r)
    (hd : DividesCoform A B C p q r) (hz : zeroTrace A B C p q r = 0)
    (h₀ : mu A B C N 0 = 0) (h₁ : mu A B C N 1 = 0) (h₂ : mu A B C N 2 ≠ 0) :
    A = 6 ∧ B = 0 ∧ C = 4 ∧ N = centralThree := by
  obtain ⟨h,j⟩ := cofactor_constant hs g hd h₀ h₁ h₂
  obtain ⟨hq,hr⟩ := fixed_qr h j
  subst q r
  have hq' := quart_vanish hz
  have hc := cubic_vanish hq' (quint_vanish hd.1)
  rcases hs with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact (straight_stop hq' hc).elim
  · have hp := gap_zero hq' hc
    rw [hp,show qOf 6 0 = 8 by decide,show rOf 6 0 0 = 0 by decide] at g
    exact ⟨rfl,rfl,rfl,central_factor g⟩
  · exact (fifth_stop hq' hc).elim
  · exact (sixth_stop hq' hc).elim

theorem only_offset (hs : Signature A B C) (m : N.card = 2 ∨ N.card = 3)
    (hn : ∀ x ∈ N, weight A B C x ≠ 0)
    (h₀ : mu A B C N 0 = 0) (h₁ : mu A B C N 1 = 0) :
    A = 6 ∧ B = 0 ∧ C = 4 ∧ N = centralThree := by
  have h₂ := live m hn h₀ h₁
  rcases m with h|h
  · obtain ⟨x,y,hxy,rfl⟩ := Finset.card_eq_two.mp h
    exact (first_pair hxy h₀ (hn x (Finset.mem_insert_self _ _)) h₁).elim
  obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := Finset.card_eq_three.mp h
  exact offset_unique hs (sign_cubic x y z) (triple_divides hs hxy hxz hyz hn)
    ((trace_zero hxy hxz hyz).symm.trans h₀) h₀ h₁ h₂

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
