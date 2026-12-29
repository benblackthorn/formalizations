module

public import Cyc22PaleyFourPairs
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Finset.Insert

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

theorem four_wings_unique {z w : F} {i j : Fin 5} (e : fourWings z i = fourWings w j) :
    z = w ∧ i = j := by
  have he := congrArg (fun S : Keys => ∑ x ∈ S, x) e
  rw [four_pair_sum,four_pair_sum] at he
  have h := mul_left_cancel₀ (show (2 : F) ≠ 0 by decide) he
  subst w
  refine ⟨rfl,?_⟩
  by_contra hn
  have hi : z+fourRay i ∈ fourWings z i := Finset.mem_insert_self _ _
  exact Finset.disjoint_left.mp (four_pair_disjoint z hn) hi (e ▸ hi)

theorem four_triple_unique {z : F} {i j : Fin 5}
    (e : fourTriple z i = fourTriple z j) : i = j := by
  have h := congrArg (fun S : Keys => S.erase z) e
  rw [fourTriple,fourTriple,Finset.erase_insert (four_outside z i),
    Finset.erase_insert (four_outside z j)] at h
  exact (four_wings_unique h).2

theorem four_triple_of {t i j w : F} (hi : t ≠ i) (hj : t ≠ j) (hij : i ≠ j)
    (hs : t+i+j = 3*w) (hw : w=t ∨ i=w ∨ j=w) :
    ∃ r, fourTriple w r = {t,i,j} := by
  rcases hw with e|e|e
  · subst w
    obtain ⟨r,hr⟩ := four_pair_of (z := t) hij (by linear_combination -hs)
    exact ⟨r,by rw [fourTriple,hr]⟩
  · subst w
    obtain ⟨r,hr⟩ := four_pair_of (z := i) hj (by linear_combination -hs)
    exact ⟨r,by rw [fourTriple,hr,Finset.insert_comm i t]⟩
  · subst w
    obtain ⟨r,hr⟩ := four_pair_of (z := j) hi (by linear_combination -hs)
    exact ⟨r,by rw [fourTriple,hr,Finset.insert_comm j t,four_flip j i]⟩

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
