module

public import Cyc22DigitsLabelCentralFlatJetDuoTenth
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {u v h k : F} {N : Keys} {q : C22ProjectiveRoot}
  {y t : Labels} {A B : Signal}

/-- Signed sum over pairs of triples sharing one residue. -/
abbrev duoRate (N : Keys) (u v h k : F) (g : Rate) :=
  ∑ a, fieldInk N a * (vdm ![u,v,a]*vdm ![h,k,a]*g ![u,v,a] ![h,k,a])

theorem duo_tests (hy : Clean y) (ht : Clean t) (he : signedDuo N y t u v h k = 0) :
    Tests y t (duoRate N u v h k) := by
  intro i
  apply mul_left_cancel₀ (factor_ne hy ht i)
  rw [mul_zero]
  refine Eq.trans ?_ (duo_read he (i.val+6))
  simp only [duoRate,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hp : sample (joinedOrbit y t u v h k a) (i.val+6) =
      testScale i * factor y t *
        (vdm ![u,v,a]*vdm ![h,k,a]*test i y t ![u,v,a] ![h,k,a]) :=
    phase_read i y t ![u,v,a] ![h,k,a]
  rw [hp,mul_left_comm (testScale i * factor y t) (fieldInk N a)]

theorem duo_final (hy : Clean y) (ht : Clean t) (he : signedDuo N y t u v h k = 0) :
    duoRate N u v h k (finalTest y t) = 0 := by
  have hn : 105*factor y t ≠ 0 :=
    mul_ne_zero (by decide : (105 : F) ≠ 0)
      (fun e => factor_ne hy ht 0 (by rw [e,mul_zero]))
  apply mul_left_cancel₀ hn
  rw [mul_zero]
  have hs := congrArg (fun z : F => 4*z) (duo_read he 10)
  change 4 * (∑ a, fieldInk N a * sample (joinedOrbit y t u v h k a) 10) = 4*0 at hs
  rw [mul_zero] at hs
  refine Eq.trans ?_ hs
  simp only [duoRate,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hp : 4*sample (joinedOrbit y t u v h k a) 10 =
      105*factor y t*(vdm ![u,v,a]*vdm ![h,k,a]*finalTest y t ![u,v,a] ![h,k,a]) :=
    phase_ten y t ![u,v,a] ![h,k,a]
  rw [mul_left_comm (4 : F) (fieldInk N a),hp,
    mul_left_comm (105 * factor y t) (fieldInk N a)]

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
