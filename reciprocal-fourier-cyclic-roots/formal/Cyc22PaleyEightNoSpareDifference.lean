module

public import Cyc22PaleyEightNoSpareSixSplit

import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.EightField

namespace NoSpare

open CentralFold CentralFold.TripleJets

variable {q : C22ProjectiveRoot} {X Y C D : Keys} {A B G H : Signal}

/-- Pointwise difference of a signal and a scaled reference signal. -/
abbrev diffAt (r : ℂ) (A G : Signal) : Signal := fun i => A i - r * G i

theorem ft_diff (q : C22ProjectiveRoot) (r : ℂ) (A G : Signal) (i : F) :
    ft q (diffAt r A G) i = ft q A i - r * ft q G i := by
  rw [ft_wave,ft_wave,ft_wave,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  dsimp only [diffAt]
  ring

theorem diff_within (r : ℂ) (a : Within X A) (g : Within X G) :
    Within X (diffAt r A G) := by
  intro i hi
  by_contra hx
  have e : A i = 0 := Classical.byContradiction fun j => hx (a i j)
  have f : G i = 0 := Classical.byContradiction fun j => hx (g i j)
  exact hi (by dsimp only [diffAt]; rw [e,f,mul_zero,sub_zero])

theorem diff_channels (w : ChannelsAt q X Y C D A B)
    (v : ChannelsAt q X Y C D G H) (r : ℂ)
    (m : ¬ (diffAt r A G = 0 ∧ diffAt r B H = 0)) :
    ChannelsAt q X Y C D (diffAt r A G) (diffAt r B H) := by
  refine ⟨diff_within r w.left v.left,diff_within r w.right v.right,?_,?_,m⟩
  · intro x hx
    have e : diffAt r A G + diffAt r B H = diffAt r (A+B) (G+H) := by
      funext i
      simp only [Pi.add_apply,diffAt]
      ring
    rw [e,ft_diff,w.plus _ hx,v.plus _ hx,mul_zero,sub_zero]
  intro x hx
  have e : diffAt r A G - diffAt r B H = diffAt r (A-B) (G-H) := by
    funext i
    simp only [Pi.sub_apply,diffAt]
    ring
  rw [e,ft_diff,w.minus _ hx,v.minus _ hx,mul_zero,sub_zero]

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
