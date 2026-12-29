module

public import Cyc22PaleyBandSixUpperLaw
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace BandSix

open SixField

namespace Upper

open IntegralJet

namespace Reduce

/-- Tape obtained by negating every entry. -/
abbrev flipped (g : Tape) : Tape := fun j n => -g j n

theorem flip_back (g : Tape) (j n d : ℕ) :
    back (flipped g) j n d = -back g j n d := by
  by_cases h : d ≤ j
  · simp only [back,flipped,ite_eq_left h,mul_neg]
  · simp only [back,ite_eq_right h,neg_zero]

theorem flip_eval (g : Tape) (j : ℕ) (x : F) :
    evaluation (flipped g) j x = -evaluation g j x := by
  simp only [evaluation,flipped,neg_mul,Finset.sum_neg_distrib]

/-- Exchange the two ordered column layers, negating exactly
the shorter signal; no row mask or primitive root is changed. -/
theorem flip {P N : Keys} {m a b c : F} {f g : Tape}
    (t : FourLaw P N m a b c f g) :
    FourLaw N P m a b c f (flipped g) := by
  refine ⟨t.x,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro j n h
    rw [flipped,t.y.far j n h,neg_zero]
  · intro j hj n hn en
    change (n.factorial : F)*(-g j n) = _
    rw [mul_neg,t.y.step j hj n hn en,flip_back]
  · intro j hj x hx
    rw [flip_eval,← sub_eq_add_neg]
    exact t.eqs.minus j hj x hx
  · intro j hj x hx
    rw [flip_eval,sub_neg_eq_add]
    exact t.eqs.plus j hj x hx

end Reduce

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
