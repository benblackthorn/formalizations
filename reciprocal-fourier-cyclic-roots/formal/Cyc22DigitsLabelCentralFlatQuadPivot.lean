module

public import Cyc22DigitsLabelCentralFlatQuadFourPhase

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (sign scale gauss_eval)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {h r v a : F} {d : Bool} {T Y D : Keys}
  {y t : Quartet} {z : Four ℂ} {A B : Signal}

variable {u k : F} {τ : ℂ} {b c : Bool} {U V : Shore} {N : Keys}

theorem pivot_phase (q : C22ProjectiveRoot) (y : Quartet) (v : F) (D A B C : Vec ℤ)
    (he : vanishes4 (embed3 D) (embed3 A) (embed3 B) (embed3 C) z) :
    ((br A B C : ℤ) : ℂ)*wave4 q y z v =
      z.1*wave4 q y (lift4 (volumeWord D A B C)) v := by
  let b := lift4 (volumeWord D A B C)
  let g := wave q y.2 v
  have hm : ((br A B C : ℤ) : ℂ)*act g z.2 = z.1*act g b.2 := by
    have eq (i : Fin 3) : ((br A B C : ℤ) : ℂ)*(g i*z.2 i) = z.1*(g i*b.2 i) := by
      rw [mul_left_comm,pivot_values D A B C he,mul_left_comm]
    rw [act,act,mul_add,mul_add,eq,eq,eq]
    ring
  change ((br A B C : ℤ) : ℂ)*(capWave q (v*y.1)*z.1 + act g z.2) =
    z.1*(capWave q (v*y.1)*((br A B C : ℤ) : ℂ) + act g b.2)
  rw [mul_add,hm]
  ring

/-- Three integer columns cannot both span the four phases
and have a common nonzero annihilator. -/
theorem pivot_cut (hy : Separated y) (hv : v ≠ 0) (hz : z ≠ 0)
    (hw : wave4 q y z v = 0) (D A B C : Vec ℤ)
    (he : vanishes4 (embed3 D) (embed3 A) (embed3 B) (embed3 C) z) :
    br A B C = 0 := by
  by_contra hn
  have hp : ((br A B C : ℤ) : ℂ) ≠ 0 := mt Int.cast_eq_zero.mp hn
  have hh : z.1 ≠ 0 := by
    intro h
    apply hz
    refine Prod.ext h ?_
    funext i
    have hi := pivot_values D A B C he i
    rw [h,zero_mul] at hi
    exact (mul_eq_zero.mp hi).resolve_left hp
  have hm := pivot_phase q y v D A B C he
  rw [hw,mul_zero] at hm
  have ha := phase_four hy hv (lift_steady q (volumeWord D A B C))
    ((mul_eq_zero.mp hm.symm).resolve_left hh)
  exact hp (congrArg Prod.fst ha)

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
