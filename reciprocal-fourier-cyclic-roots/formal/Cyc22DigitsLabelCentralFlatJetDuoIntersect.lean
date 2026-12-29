module

public import Cyc22DigitsLabelCentralFlatJetDuoBinary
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

/-- A nontrivial frequency sums to the full group-ring word,
not to zero. It is its product with a difference that vanishes. -/
theorem full_translate (s : F) {d : F} (hd : d ≠ 0) :
    (∑ a : F, pulse (a*d)) * pulse s = ∑ a : F, pulse a := by
  rw [Finset.sum_mul]
  calc
    _ = ∑ a, pulse (changeKey s d a) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← pulse_add,changeKey,add_comm (a*d),mul_comm a]
    _ = _ := Equiv.sum_comp (changeEquiv s hd) pulse

theorem pulse_filter (x z : F) (C : Bits) (hc : ∃ s t, C = pulse s - pulse t) :
    (∑ a : F, pulse (a*x) * (pulse (a*(-z))*C)) = if x = z then C else 0 := by
  calc
    _ = (∑ a : F, pulse (a*(x-z))) * C := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← mul_assoc,← pulse_add,← mul_add,sub_eq_add_neg]
    _ = _ := by
      by_cases he : x = z
      · rw [ite_eq_left he]
        have hj : ((11 : ℕ) : Bits) = 1 := by
          rw [AddMonoidAlgebra.natCast_def,show ((11 : ℕ) : ZMod 2) = 1 by decide]; rfl
        simp only [he,sub_self,mul_zero,pulse_zero,Finset.sum_const,nsmul_one,
          Finset.card_univ,ZMod.card,hj,one_mul]
      · rw [ite_eq_right he]
        obtain ⟨s,t,rfl⟩ := hc
        rw [mul_sub,full_translate s (sub_ne_zero.mpr he),
          full_translate t (sub_ne_zero.mpr he),sub_self]

theorem fork_always (t : Labels) (h k : F) (i : Fin 3) :
    ∃ s d, forkAt t h k i = pulse s - pulse d := by
  fin_cases i <;> simp [forkAt,axle,bitRay] <;> exact ⟨_,_,rfl⟩

/-- Sum of the three weights whose labelled site matches the query. -/
abbrev gateBits (t : Labels) (C : Vec Bits) (x : F) :=
  (if x = t 0 then C 0 else 0) + (if x = t 1 then C 1 else 0) +
    (if x = t 2 then C 2 else 0)

theorem gate_read (x : F) (t : Labels) (h k : F) :
    (∑ a : F, pulse (a*x)*act (bitRay (-t) a) (forkAt (-t) h k)) =
      gateBits t (forkAt (-t) h k) x := by
  simp only [act,bitRay,Pi.neg_apply,mul_add,Finset.sum_add_distrib]
  rw [pulse_filter _ _ _ (fork_always (-t) h k 0),
    pulse_filter _ _ _ (fork_always (-t) h k 1),
    pulse_filter _ _ _ (fork_always (-t) h k 2)]

theorem sum_bit_gate (y t : Labels) (h k : F) (B : Vec Bits) :
    (∑ a, act (bitRay y a) B * act (bitRay (-t) a) (forkAt (-t) h k)) =
      act B (fun i => gateBits t (forkAt (-t) h k) (y i)) := by
  let w (a : F) := act (bitRay (-t) a) (forkAt (-t) h k)
  calc
    _ = ∑ a, (B 0*(pulse (a*y 0)*w a)+B 1*(pulse (a*y 1)*w a)+
      B 2*(pulse (a*y 2)*w a)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        change act (bitRay y a) B * w a = _
        unfold act bitRay
        ring
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,
        ← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum]
      unfold w
      rw [gate_read,gate_read,gate_read]; rfl

theorem meet_zero {N : Keys} {y t : Labels} {u v h k : F}
    (he : signedDuo N y t u v h k = 0) :
    act (forkAt y u v) (fun i => gateBits t (forkAt (-t) h k) (y i)) = 0 :=
  (sum_bit_gate y t h k _).symm.trans (binary_duo he)

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
