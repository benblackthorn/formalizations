module

public import Cyc22PaleyBandSevenSingleMoment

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

variable {A B C : F} {N : Keys}

theorem pair_signature (h : Signature A B C) : 15*A^2+4*C ≠ 0 := by
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide

theorem pair_block (h : Signature A B C) (m : N.card = 2)
    (hn : ∀ x ∈ N, weight A B C x ≠ 0) (h₀ : mu A B C N 0 = 0)
    (h₂ : mu A B C N 2 = 0) : 2*mu A B C N 3 + 5*A*mu A B C N 1 ≠ 0 := by
  obtain ⟨x,y,hxy,rfl⟩ := Finset.card_eq_two.mp m
  have h₁ := first_pair hxy h₀ (hn x (Finset.mem_insert_self _ _))
  have hs : x+y = 0 := by
    apply mul_right_cancel₀ h₁
    rw [pair_mu hxy] at h₀ h₂ ⊢
    linear_combination h₂ + x*y*h₀
  have hy : y = -x := eq_neg_of_add_eq_zero_right hs
  intro h₃
  have ht : 2*x^2+5*A = 0 := by
    apply mul_right_cancel₀ h₁
    rw [pair_mu hxy,pair_mu hxy] at h₃
    rw [pair_mu hxy]
    rw [hy] at h₃ ⊢
    linear_combination h₃
  rw [pair_mu hxy,hy] at h₀
  unfold weight at h₀
  apply pair_signature h
  linear_combination 2*h₀ - (2*x^2-3*A)*ht

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
