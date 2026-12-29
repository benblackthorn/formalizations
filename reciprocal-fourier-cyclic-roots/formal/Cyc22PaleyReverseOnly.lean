module

public import Cyc22PaleyDoublePhysical
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Lemmas

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

/-- No constraints are placed on the overlap of the two column
words. Both possible orders of the same two words are retained. -/
theorem reverse_only {q : C22ProjectiveRoot} {U V : Shore}
    (hp : (U,V) ∈ positiveSites q 8 10) (hn : NoEightParent q U V)
    (he : (U,V) ∉ oppositeCell) :
    (keys U 0).card = 4 ∧ (keys U 1).card = 4 ∧ Disjoint (keys U 0) (keys U 1) ∧
    ∃ C D : Keys, ((C = keys V 0 ∧ D = keys V 1) ∨ (C = keys V 1 ∧ D = keys V 0)) ∧
      C.card = 7 ∧ D.card = 3 ∧
      ∃ A B, ChannelsAt q (keys U 0) (keys U 1) C D A B := by
  obtain ⟨hu,hv,⟨A,B,v⟩,h⟩ := eight_residual hp hn he
  rcases h with ⟨ha,hd,hr⟩|⟨ha,hd,hj⟩
  · exact (physical_double_impossible hu hv ha hd hr v).elim
  have ht := key_total U
  have hm := key_majority U
  have hs := key_total V
  have hk := key_majority V
  refine ⟨by omega,by omega,Finset.disjoint_iff_inter_eq_empty.mpr
    (Finset.card_eq_zero.mp ((key_inter U).trans hj)),?_⟩
  by_cases h : (keys V 0).card = 7
  · exact ⟨keys V 0,keys V 1,.inl ⟨rfl,rfl⟩,h,by omega,A,B,v⟩
  · exact ⟨keys V 1,keys V 0,.inr ⟨rfl,rfl⟩,by omega,by omega,A,-B,v.exchange⟩

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
