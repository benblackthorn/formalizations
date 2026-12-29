module

public import Cyc22PaleyEightNoSpareTwoRemainder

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

open CentralFold.QuadJets CentralFold.QuadJets.Seven.Exterior

namespace TwoCut

open FiveCut FourCut

variable {H t s p j k c d : F}

theorem Omission.forced_root (l : Omission H t s p j k c)
    (r : Omission H t s p j k d) (n : c ≠ d) :
    quart s p j k t = 0 := by
  obtain ⟨a,b⟩ := l.front r n
  have u := l.remainder a b
  have v := r.remainder a b
  have z : j = -2*t^3 := by
    apply mul_left_cancel₀ (mul_ne_zero (by decide : (4:F) ≠ 0) (sub_ne_zero.mpr n))
    linear_combination u - v
  rw [z] at u
  have w : k = 10*t^4+4*t^2*H := by
    apply mul_left_cancel₀ (by decide : (5:F) ≠ 0)
    linear_combination -u - (4*t^4+t^2*H)*(by decide : (11:F) = 0)
  rw [a,b,z,w,quart]
  linear_combination (t^4+H*t^2)*(by decide : (11:F) = 0)

/-- The same key t cannot be at once an outer quartic root and
strictly outside that quartet. -/
theorem Probes.contradiction {x y : Quartet} {h a b : F}
    (p : Probes x y h a b c d t) (m : Aligned x y)
    (na : t ≠ a) (nb : t ≠ b) (nc : t ≠ c) (nd : t ≠ d) : False := by
  have l := (p.rhs.forms m p.right).other c
  have r := (p.lhs.forms m p.left).omitAt d
  have v := l.forced_root r p.cd
  rw [quart_split] at v
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr na)
    (sub_ne_zero.mpr nb)) (sub_ne_zero.mpr nc)) (sub_ne_zero.mpr nd)) v

end TwoCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
