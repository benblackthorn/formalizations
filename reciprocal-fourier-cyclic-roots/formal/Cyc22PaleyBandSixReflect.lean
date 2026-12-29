module

public import Cyc22PaleyBandSixReadback
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Erase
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

theorem crowns_count (z : F) {i j : Fin 5} (h : i ≠ j) :
    (insert z (arms z i j) : Keys).card = 5 := by
  rw [Finset.card_insert_of_notMem (arms_out z i j),arms_count z h]

theorem radius_mem (z : F) (i j l : Fin 5) :
    z + fourRay l ∈ arms z i j ↔ l = i ∨ l = j := by
  have e (r : Fin 5) : z + fourRay l ∈ fourWings z r ↔ l = r := by
    constructor
    · intro hx
      by_contra hn
      exact Finset.disjoint_left.mp (four_pair_disjoint z hn)
        (Finset.mem_insert_self _ _) hx
    · rintro rfl
      exact Finset.mem_insert_self _ _
  rw [arms,Finset.mem_union,e,e]

theorem recover_arms {z : F} {i j k l : Fin 5} (h : i < j) (g : k < l)
    (ha : arms z i j = arms z k l) : i = k ∧ j = l := by
  have e (r : Fin 5) : (r = i ∨ r = j) ↔ (r = k ∨ r = l) := by
    rw [← radius_mem z i j r,← radius_mem z k l r,ha]
  have a := (e i).mp (.inl rfl)
  have b := (e j).mp (.inr rfl)
  omega

theorem recover_crown {z : F} {i j k l : Fin 5} (h : i < j) (g : k < l)
    (ha : (insert z (arms z i j) : Keys) = insert z (arms z k l)) :
    i = k ∧ j = l := by
  have he := congrArg (fun S : Keys => S.erase z) ha
  rw [Finset.erase_insert (arms_out z i j),Finset.erase_insert (arms_out z k l)] at he
  exact recover_arms h g he

/-- For the balanced column mask the two parity blocks are ordered.
They determine their common centre before either radius is read. -/
theorem recover_triples {z w : F} {i j k l : Fin 5}
    (e : pack (fourTriple z i) (fourTriple z j) = pack (fourTriple w k) (fourTriple w l)) :
    z = w ∧ i = k ∧ j = l := by
  have a := congrArg (fun U => keys U 0) e
  have b := congrArg (fun U => keys U 1) e
  simp only [pack_even,pack_odd] at a b
  have ht (x : F) (r : Fin 5) : (∑ y ∈ fourTriple x r, y) = 3*x := by
    rw [fourTriple,Finset.sum_insert (four_outside x r),four_pair_sum]
    ring
  have hs := congrArg (fun S : Keys => ∑ x ∈ S, x) a
  rw [ht,ht] at hs
  have he := mul_left_cancel₀ (show (3 : F) ≠ 0 by decide) hs
  subst w
  exact ⟨rfl,four_triple_unique a,four_triple_unique b⟩

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
