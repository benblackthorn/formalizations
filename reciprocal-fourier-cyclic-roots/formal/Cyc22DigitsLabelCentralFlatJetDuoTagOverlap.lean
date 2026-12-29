module

public import Cyc22DigitsLabelCentralFlatJetDuoTagParameters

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

namespace DuoPlate

variable {X Z : DuoPlate} {u v h k : F} {N : Keys} {y t : Labels}
  {q : C22ProjectiveRoot} {b c i j : Bool}

theorem overlap_clean : overlap.Cleanly :=
  ⟨by decide,by decide,by constructor <;> decide⟩

theorem reflected_clean : reflectedOverlap.Cleanly :=
  overlap_clean.mirror.travel 1 (by decide) 0 one_ne_zero

theorem overlap_gate (C : Vec Bits) :
    gateBits overlap.t C (overlap.y 0) = 0 ∧
    gateBits overlap.t C (overlap.y 1) = C 0 ∧
    gateBits overlap.t C (overlap.y 2) = C 2 := by
  refine ⟨gate_absent (by decide) _,?_,?_⟩
  · rw [gateBits,ite_eq_left (show overlap.y 1 = overlap.t 0 by decide),
      ite_eq_right (show overlap.y 1 ≠ overlap.t 1 by decide),
      ite_eq_right (show overlap.y 1 ≠ overlap.t 2 by decide),add_zero,add_zero]
  rw [gateBits,ite_eq_right (show overlap.y 2 ≠ overlap.t 0 by decide),
    ite_eq_right (show overlap.y 2 ≠ overlap.t 1 by decide),
    ite_eq_left (show overlap.y 2 = overlap.t 2 by decide),zero_add,zero_add]

/-- The wrong axial sign passes the moment cut but gives
an odd cofactor at the *same* site 1, not just a changed mass. -/
theorem overlap_false : ¬overlap.Silent := by
  intro he
  have hp := meet_zero he
  obtain ⟨h₀,h₁,h₂⟩ := overlap_gate (forkAt (-overlap.t) overlap.h overlap.k)
  rw [act,h₀,h₁,h₂,mul_zero,zero_add] at hp
  change (pulse (9*7)*pulse (2*5)-pulse (9*5)*pulse (2*7)) *
      (pulse (10*(-8))*pulse (1*(-7))-pulse (10*(-7))*pulse (1*(-8))) +
    (pulse (9*5)*pulse (2*10)-pulse (9*10)*pulse (2*5)) *
      (pulse (10*(-10))*pulse (1*(-8))-pulse (10*(-8))*pulse (1*(-10))) = 0 at hp
  simp only [sub_eq_add_neg,bits_neg,add_mul,mul_add,← pulse_add] at hp
  have hc := congrArg (fun z : Bits => z.coeff 1) hp
  simp only [show (0 : Bits).coeff 1 = 0 by rfl] at hc
  simp only [pulse,AddMonoidAlgebra.coeff_add,add_apply,AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply] at hc
  revert hc
  decide

theorem reflected_false (q : C22ProjectiveRoot) : ¬reflectedOverlap.Silent := by
  rw [reflectedOverlap,travel_silent _ _ (by decide : (-1 : F) ≠ 0) _ one_ne_zero,
    mirror_silent q overlap_clean]
  exact overlap_false

end DuoPlate

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
