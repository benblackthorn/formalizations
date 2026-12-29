module

public import Cyc22PaleyCompletion
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Erase

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

/-- C is the larger word. If it is odd, the two column equations
must have been exchanged before applying this structure. -/
structure TwoKeys (C D : Keys) : Prop where
  big : C.card = 5
  small : D.card = 4
  apart : Disjoint C D

/-- Two distinct residues omitted from the union of the selected sets. -/
structure TwoHoles (C D : Keys) (h k : F) : Prop extends TwoKeys C D where
  distinct : h ≠ k
  missing : C ∪ D = (Finset.univ.erase h).erase k

theorem TwoKeys.size {C D : Keys} (b : TwoKeys C D) : (C ∪ D).card = 9 := by
  rw [Finset.card_union_of_disjoint b.apart,b.big,b.small]

theorem TwoKeys.choose {C D : Keys} (b : TwoKeys C D) :
    ∃ h k : F, TwoHoles C D h k := by
  have hc : ((C ∪ D)ᶜ).card = 2 := by rw [key_compl,b.size]
  obtain ⟨h,k,hn,e⟩ := Finset.card_eq_two.mp hc
  refine ⟨h,k,⟨b,hn,?_⟩⟩
  apply Finset.ext
  intro i
  have he : i ∉ C ∪ D ↔ i = h ∨ i = k := by
    rw [← Finset.mem_compl,e,Finset.mem_insert,Finset.mem_singleton]
  have hh := not_congr he
  rw [not_not,not_or] at hh
  rw [hh,Finset.mem_erase,Finset.mem_erase,and_iff_left (Finset.mem_univ _)]
  exact and_comm

theorem TwoHoles.no_second {C D : Keys} {h k : F} (b : TwoHoles C D h k) :
    k ∉ C ∪ D := by
  rw [b.missing]
  exact Finset.notMem_erase _ _

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
