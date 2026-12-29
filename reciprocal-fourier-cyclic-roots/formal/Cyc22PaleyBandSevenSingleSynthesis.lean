module

public import Cyc22PaleyBandSevenSingleFunctional
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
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

/-- Taking the positive transform in x of a tone at y−x recovers
the *same* frequency t, not its negative. -/
theorem single_tone (q : C22ProjectiveRoot) (y t r : F) (u : ℂ) :
    (∑ x : F, u * capWave q (t*(y-x)) * capWave q (r*x)) =
      if t = r then 11 * u * capWave q (r*y) else 0 := by
  have he (x : F) : u * capWave q (t*(y-x)) * capWave q (r*x) =
      u * capWave q (t*y) * capWave q (x*(r-t)) := by
    rw [mul_assoc,mul_assoc,← capWave_add,← capWave_add]
    rw [show t*(y-x)+r*x = t*y+x*(r-t) by ring]
  simp only [he,← Finset.mul_sum]
  by_cases h : t = r
  · subst t
    simp only [sub_self,mul_zero,capWave_zero,Finset.sum_const,Finset.card_univ,
      ZMod.card,nsmul_eq_mul,ite_true]
    ring
  · rw [capWave_sum q (sub_ne_zero.mpr (Ne.symm h)),mul_zero,ite_eq_right h]

theorem superpose (q : C22ProjectiveRoot) (y r : F) (S : Keys) (w : Signal) :
    (∑ x : F, (∑ t ∈ S, w t * capWave q (t*(y-x))) * capWave q (r*x)) =
      if r ∈ S then 11 * w r * capWave q (r*y) else 0 := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [single_tone,Finset.sum_ite_eq']

/-- Twice the wave functional evaluated at a reflected argument. -/
@[expose] def synthesis (q : C22ProjectiveRoot) (y : F)
    (H N : Keys) (w : Signal) (b : ℂ) : Signal :=
  fun x => 2 * functional q w b H N (y-x)

theorem synthesis_read (q : C22ProjectiveRoot) (y r : F)
    (H N : Keys) (w : Signal) (b : ℂ) :
    ft q (synthesis q y H N w b) r =
      2 * ((if r ∈ H then 11 * w r * capWave q (r*y) else 0) +
        (if r ∈ N then 11 * b * capWave q (r*y) else 0)) := by
  rw [ft_wave]
  have he := congrArg (fun u : ℂ => 2*u)
    (congrArg₂ (· + ·) (superpose q y r H w) (superpose q y r N (fun _ => b)))
  refine Eq.trans ?_ he
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [synthesis,functional,Finset.mul_sum,mul_assoc 2,add_mul]

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
