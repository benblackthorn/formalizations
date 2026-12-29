module

public import Cyc22DigitsLabelCentralFlatJetExhaust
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

/-- Testing every integer coefficient without choosing a
specialization of the root. -/
theorem read_all (a : CoeffRow) (x : F) :
    pairWith (spot x) a = a x := by
  rw [pair_eval,Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
  · simp [spot]
  · intro r _ hr
    simp [spot,hr.symm]

theorem nested_pair (g a b : CoeffRow) :
    pairWith g (conv a b) =
      pairWith (fun i => pairWith (fun j => g (i+j)) b) a := by
  rw [conv_at]
  simp only [pair_eval,Int.cast_id,Finset.mul_sum,mul_assoc]

theorem convolution_zero (a b : CoeffRow) :
    conv a b 0 = ∑ i, a i * b (-i) := by
  rw [← read_all (conv a b) 0,conv_at]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_eq_single_of_mem (-i) (Finset.mem_univ _)]
  · simp [spot]
  intro j _ hj
  have hn : 0 ≠ i+j := fun e => hj (eq_neg_of_add_eq_zero_right e.symm)
  simp [spot,hn]

/-- Phase translation arising from two affine changes and a triple sum. -/
abbrev unitShift (u d h b : F) (x : Labels) (i j k : F) :=
  h * (3*u+d*(i+j+k)) + b*u*total x

theorem exponent_move (u d h b : F) (x : Labels) (i j k : F) :
    dotAt (changeThree h b x) (changeKey u d i) (changeKey u d j) (changeKey u d k) =
      unitShift u d h b x i j k + b*d*dotAt x i j k := by
  unfold dotAt changeThree changeKey unitShift total
  ring

/-- Factoring all row and column translations out of one
alternant gives the same affine key for all six terms. -/
theorem moved_orbit (g : CoeffRow) (u d h b : F) (x : Labels) (i j k : F) :
    pairWith g (orbit (changeThree h b x)
      (changeKey u d i) (changeKey u d j) (changeKey u d k)) =
    pairWith (fun r => g (unitShift u d h b x i j k + b*d*r)) (orbit x i j k) := by
  have hm (r s t : F) (he : r+s+t = i+j+k) :
      unitShift u d h b x r s t = unitShift u d h b x i j k := by
    unfold unitShift
    rw [he]
  simp only [orbit_at,exponent_move,hm j k i (by ring),hm k i j (by ring),
    hm i k j (by ring),hm k j i (by ring),hm j i k (by ring)]

theorem moved_neg (h b : F) (t : Labels) :
    -(changeThree h b t) = changeThree (-h) b (-t) := by
  funext j
  simp only [changeThree,changeKey,Pi.neg_apply]
  ring

/-- Drift key from the translation and the difference of the label totals. -/
abbrev driftKey (u d h b : F) (y t : Labels) :=
  -h*d+b*u*(total y-total t)

theorem crossed_pair (g : CoeffRow) (u d h b : F) (y t : Labels) (i j : F) :
    pairWith g (crossed (changeThree h b y) (changeThree h b t)
      (changeKey u d 0) (changeKey u d 1) (changeKey u d i) (changeKey u d j)) =
      pairWith (fun x => g (driftKey u d h b y t+b*d*x)) (crossed y t 0 1 i j) := by
  rw [crossed,crossed,nested_pair,nested_pair,moved_neg,moved_orbit]
  have hh (r s : F) :
      unitShift u d h b y 0 i j + b*d*r +
          (unitShift u d (-h) b (-t) 1 i j + b*d*s) =
      driftKey u d h b y t + b*d*(r+s) := by
    rw [unitShift,unitShift,total_neg,driftKey]
    ring
  simp only [moved_orbit,hh]

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
