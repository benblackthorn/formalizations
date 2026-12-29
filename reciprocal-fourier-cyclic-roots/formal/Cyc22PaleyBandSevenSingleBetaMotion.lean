module

public import Cyc22PaleyBandSevenSingleBetaNode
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

namespace Reciprocal

/-- Fourier signal modulated by twice the chosen step. -/
@[expose] def spun (q : C22ProjectiveRoot) (s : F) (A : Signal) : Signal :=
  fun t => ft q A t * capWave q (t*(2*s))

theorem spin_sum (q : C22ProjectiveRoot) {s : F} {A : Signal}
    (h : Within (orbit s) A) (t : F) :
    spun q s A t = ∑ k ∈ orbit s, A k * capWave q (t*(k+2*s)) := by
  rw [spun,within_ft q h,Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_assoc,← capWave_add,mul_add]

/-- Fifth-order recurrence with coefficients paired in reverse order. -/
abbrev Reversible (a b : ℂ) (g : Signal) : Prop :=
  ∀ t : F, g (t+5) = a*g (t+4)-b*g (t+3)+b*g (t+2)-a*g (t+1)+g t

theorem spin_step (q : C22ProjectiveRoot) {s : F} {A : Signal}
    (hs : s ≠ 0) (h : Within (orbit s) A) :
    Reversible (axle q s) (lever q s) (spun q s A) := by
  intro t
  simp only [spin_sum q h,Finset.mul_sum,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  have he (n : ℕ) : capWave q ((t+(n : F))*(k+2*s)) =
      capWave q (t*(k+2*s)) * capWave q (k+2*s) ^ n := by
    rw [add_mul,capWave_add,tone_pow]
  have hv := node_law q hs hk
  dsimp only at hv
  have h₅ := he 5
  have h₄ := he 4
  have h₃ := he 3
  have h₂ := he 2
  have h₁ := he 1
  simp only [Nat.cast_ofNat] at h₅ h₄ h₃ h₂
  rw [Nat.cast_one] at h₁
  rw [h₅,h₄,h₃,h₂,h₁,hv]
  ring

theorem unspin (q : C22ProjectiveRoot) (s : F) (A : Signal) (t : F) :
    ft q A t = spun q s A t * capWave q ((-(2*t))*s) := by
  rw [spun,mul_assoc,← capWave_add,show t*(2*s) + -(2*t)*s = 0 by ring,capWave_zero,
    mul_one]

theorem reflected_sum (q : C22ProjectiveRoot) {s t : F} {A : Signal} {u : ℂ}
    (h : spun q s A t = u) (h' : spun q s A (-t) = u) :
    ft q A t + ft q A (-t) = beta q s (2*t)*u := by
  rw [unspin q s A t,unspin q s A (-t),h,h',mul_neg,neg_neg,beta]
  ring

end Reciprocal

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
