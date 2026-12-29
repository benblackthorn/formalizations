module

public import Cyc22DigitsLabelCentralFlatJetBills
import Mathlib.Algebra.BigOperators.Fin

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

theorem c_charge (e : Bool) (f : Tariff) :
    cCost e f = if e then 3*f (0,1)+12*f (2,1) else 12*f (2,1) := by
  cases e
  · change (∑ i : Fin 3, ((cData false i).ways : ℤ) * f ((cData false i).loss,1)) = _
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
    change 4*f (2,1)+(4*f (2,1)+(4*f (2,1)+0)) = 12*f (2,1)
    ring
  · change (∑ i : Fin 6, ((cData true i).ways : ℤ) * f ((cData true i).loss,1)) = _
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
    change 1*f (0,1)+(1*f (0,1)+(1*f (0,1)+
      (4*f (2,1)+(4*f (2,1)+(4*f (2,1)+0))))) = 3*f (0,1)+12*f (2,1)
    ring

theorem r_sym_charge (hide : Bool) (f : Tariff) : rCost true hide f = 3*f (1,0) := by
  change (∑ i : Fin 3, ((rData true i).ways : ℤ) * rTicket hide f (rData true i)) = _
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  cases hide <;> change 1*f (1,0)+(1*f (1,0)+(1*f (1,0)+0)) = 3*f (1,0) <;> ring

theorem r_skew_full (f : Tariff) : rCost false true f = 7*f (0,0)+7*f (1,0) := by
  change (∑ i : Fin 15, ((rData false i).ways : ℤ) * rTicket true f (rData false i)) = _
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change 1*f (0,0)+(1*0+(1*f (0,0)+(1*0+
    (1*f (1,0)+(1*f (1,0)+(1*f (0,0)+(1*f (0,0)+
    (4*f (1,0)+(1*f (0,0)+(1*0+(1*0+
    (1*f (1,0)+(1*f (0,0)+(1*f (0,0)+0)))))))))))))) = 7*f (0,0)+7*f (1,0)
  ring

theorem r_skew_hole (f : Tariff) : rCost false false f = 11*f (0,0)+7*f (1,0) := by
  change (∑ i : Fin 15, ((rData false i).ways : ℤ) * rTicket false f (rData false i)) = _
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change 1*f (0,0)+(1*f (0,0)+(1*f (0,0)+(1*f (0,0)+
    (1*f (1,0)+(1*f (1,0)+(1*f (0,0)+(1*f (0,0)+
    (4*f (1,0)+(1*f (0,0)+(1*f (0,0)+(1*f (0,0)+
    (1*f (1,0)+(1*f (0,0)+(1*f (0,0)+0)))))))))))))) = 11*f (0,0)+7*f (1,0)
  ring

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
