module

public import Cyc22SquareTails
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

/-- Positive contribution summed over eleven indices at the fixed row width. -/
@[expose] def positiveRow (h : ℕ) : ℤ :=
  ∑ i ∈ Finset.range 11, positiveTerm h i

private theorem box_level (C : Keys) (i : ℕ) :
    (∑ z ∈ boxes C,
      (-1 : ℤ)^11 * boxTerm C.card i z.1 * boxTerm (11-C.card) i z.2) =
      positiveTerm C.card i := by
  have hh : (host (Cᶜ)).card = 11+(11-C.card) := by
    rw [host_card,key_compl]
  rw [boxes,Finset.sum_product]
  rw [← Finset.sum_mul_sum (host C).powerset (host (Cᶜ)).powerset
    (fun S => (-1 : ℤ)^11 * boxTerm C.card i S) (boxTerm (11-C.card) i)]
  rw [← Finset.mul_sum,tail_value (host_card C),tail_value hh,tails_positive]

theorem fibre_value (C : Keys) :
    (∑ p ∈ fibre C, signedUnit p * (pulse p : ℤ)) = positiveRow C.card := by
  calc
    _ = ∑ z ∈ boxes C, boxScore C.card z := by
      refine Finset.sum_nbij' (encode C) (decode C) (fun p _ => encode_mem C p)
        (fun z _ => decode_mem C z) (fun _ hp => decode_encode hp)
        (fun _ hz => encode_decode hz) ?_
      intro p hp
      exact box_score hp
    _ = _ := by
      unfold boxScore positiveRow
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => box_level C i

/-- Four times a positive sum over the possible numbers of
even selected columns; h=0 and h=11 are both identically zero. -/
@[expose] def positiveBulk : ℤ :=
  4 * ∑ h ∈ Finset.range 12, (Nat.choose 11 h : ℤ) * positiveRow h

theorem pulse_sum :
    (∑ p : Masks, signedUnit p * (pulse p : ℤ)) =
      ∑ h ∈ Finset.range 12, (Nat.choose 11 h : ℤ) * positiveRow h := by
  let allC : Finset Keys := (Finset.univ : Keys).powerset
  have hmap : ∀ p ∈ (Finset.univ : Finset Masks), keys p.2 0 ∈ allC :=
    fun _ _ => Finset.mem_powerset.mpr (Finset.subset_univ _)
  calc
    _ = ∑ C ∈ allC, ∑ p ∈ fibre C, signedUnit p * (pulse p : ℤ) :=
      by
        refine (Finset.sum_fiberwise_of_maps_to (g := fun p : Masks => keys p.2 0)
          hmap (fun p => signedUnit p * (pulse p : ℤ))).symm.trans ?_
        apply Finset.sum_congr rfl
        intro C _
        have h : (Finset.univ.filter fun p : Masks => keys p.2 0 = C) = fibre C := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_fibre]
        rw [h]
    _ = ∑ C ∈ allC, positiveRow C.card :=
      Finset.sum_congr rfl fun C _ => fibre_value C
    _ = _ := by
      unfold allC
      rw [Finset.sum_powerset_apply_card positiveRow,Finset.card_univ,ZMod.card]
      simp only [nsmul_eq_mul]

theorem both_sum :
    (∑ p : Masks, signedUnit p * (bothExcess p : ℤ)) = positiveBulk := by
  rw [four_pulses,pulse_sum,positiveBulk]

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
