module

public import Cyc22PaleyBandSevenSingleTrace
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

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

variable {A B C p q r : F} {N : Keys}

theorem outside_moment (hs : Signature A B C) (g : SignCubic N p q r)
    (hd : DividesCoform A B C p q r) {n : ℕ} (hn : n ≤ 1) :
    quadDiff A p q*mu A B C N (n+2) + lineDiff A B p q r*mu A B C N (n+1) +
      constDiff A B C p q r*mu A B C N n = 0 := by
  calc
    _ = ∑ x ∈ N, x^n*weight A B C x*outside A B C p q r x := by
      simp only [mu,Finset.mul_sum,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [outside_value g hx,pow_add,pow_add]
      ring
    _ = ∑ x : F, x^n*weight A B C x*outside A B C p q r x := by
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
      rw [mul_assoc,outside_zero hs g hd hx,mul_zero]
    _ = 0 := outside_full A B C p q r hn

theorem cofactor_constant (hs : Signature A B C) (g : SignCubic N p q r)
    (hd : DividesCoform A B C p q r) (h₀ : mu A B C N 0 = 0)
    (h₁ : mu A B C N 1 = 0) (h₂ : mu A B C N 2 ≠ 0) :
    quadDiff A p q = 0 ∧ lineDiff A B p q r = 0 := by
  have h := outside_moment hs g hd (n := 0) (by decide)
  have h' := outside_moment hs g hd (n := 1) (by decide)
  rw [show 0+2 = 2 from rfl,show 0+1 = 1 from rfl,h₀,h₁] at h
  have hq : quadDiff A p q = 0 := by
    apply mul_right_cancel₀ h₂
    linear_combination h
  refine ⟨hq,?_⟩
  rw [show 1+1 = 2 from rfl,hq,h₁] at h'
  apply mul_right_cancel₀ h₂
  linear_combination h'

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
