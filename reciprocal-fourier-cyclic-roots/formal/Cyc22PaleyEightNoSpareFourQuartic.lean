module

public import Cyc22PaleyEightNoSpareFourRowRoots

import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal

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

namespace FourCut

open FiveCut

open CentralFold.QuadJets.Seven.Sixth

/-- Explicit fourth coefficient with the frequency triple first. -/
theorem term4 (A B : Triple) (x : F) :
    (termAt A B x).coeff 4 =
      6*x^4+6*x^2*(7*A.q*B.q)+x*(4*A.u*B.u)+
      ((3*A.q^2+3*A.e)*B.q^2+(3*A.q^2+4*A.e)*B.e) := by
  rw [termAt,Polynomial.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    show 4-0 = 4 by rfl,show 4-1 = 3 by rfl,show 4-2 = 2 by rfl,
    show 4-3 = 1 by rfl,show 4-4 = 0 by rfl]
  have e₂ : (exponential x).coeff 2 = 6*x^2 := by
    rw [exponential,packet_get _ (by decide : 2 ≤ 6)]
    rw [div_eq_mul_inv,show ((2:ℕ).factorial : F)⁻¹ = 6 from
      inv_eq_of_mul_eq_one_right (by decide),mul_comm]
  have e₄ : (exponential x).coeff 4 = 6*x^4 := by
    rw [exponential,packet_get _ (by decide : 4 ≤ 6)]
    rw [div_eq_mul_inv,show ((4:ℕ).factorial : F)⁻¹ = 6 from
      inv_eq_of_mul_eq_one_right (by decide),mul_comm]
  rw [(exponential_jet x).start,(exponential_jet x).slope,e₂,e₄]
  simp only [packet_get (schur A B) (by decide : 4 ≤ 6),
    packet_get (schur A B) (by decide : 3 ≤ 6),
    packet_get (schur A B) (by decide : 2 ≤ 6),
    packet_get (schur A B) (by decide : 1 ≤ 6),
    packet_get (schur A B) (by decide : 0 ≤ 6),schur]
  ring

/-- Triple with zero followed by one and minus one. -/
abbrev spine : CentralFold.TripleJets.Labels := ![0,1,-1]

theorem spine_clean : Clean spine := by decide

theorem Normal.spine_mem {q : C22ProjectiveRoot} {X Y C D : Keys}
    (f : Normal X Y C D) (h : Holds q X Y C D) :
    Sites spine = missing X Y := by
  obtain ⟨m,hm,e⟩ := pack_three f.toFrame.omitted
  obtain ⟨_,a,b,_⟩ := f.row_roots h hm e
  rw [← e]
  ext x
  rw [cubic_exact (f.center hm e),a,b,cubic_exact (show center3 spine = 0 by decide),
    show middle spine = -1 by decide,show base spine = 0 by decide]

end FourCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
