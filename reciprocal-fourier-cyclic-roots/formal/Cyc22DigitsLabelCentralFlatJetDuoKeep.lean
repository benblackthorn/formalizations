module

public import Cyc22DigitsLabelCentralFlatJetDuoChange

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

variable {u v h k : F} {N : Keys} {q : C22ProjectiveRoot}
  {y t : Labels} {A B : Signal}

theorem fill_zero {M : Signal} {S : Keys} (hs : Zeros S M) (hh : M h = 0) :
    Zeros (insert h S) M := by
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl|he
  · exact hh
  exact hs x he

theorem pop_zero {M : Signal} {S : Keys} (hs : Zeros S M) (u : F) :
    Zeros (S.erase u) M :=
  fun x hx => hs x (Finset.mem_erase.mp hx).2

/-- The witnesses A,B are never replaced by a new existence
proof. The left/right support and nontriviality fields are
the original ones. -/
theorem keep_plus_same (m : Duo u v h k N) (w : DuoAt q y t u v h k N A B)
    (hh : ft q (A+B) h = 0) :
    ChannelsAt q (Sites t)ᶜ (Sites y) (bright k (insert u N)) (dark v (insert u N)) A B := by
  rw [← m.up,dark,Finset.insert_comm v u N]
  exact ⟨w.left,w.right,pop_zero (fill_zero w.plus hh) u,w.minus,w.nontrivial⟩

theorem keep_plus_other (m : Duo u v h k N) (w : DuoAt q y t u v h k N A B)
    (hh : ft q (A+B) h = 0) :
    ChannelsAt q (Sites t)ᶜ (Sites y) (bright k N) (dark v N) A B := by
  rw [← m.fill,← m.pop]
  exact ⟨w.left,w.right,fill_zero w.plus hh,pop_zero w.minus u,w.nontrivial⟩

theorem keep_minus_same (m : Duo u v h k N) (w : DuoAt q y t u v h k N A B)
    (hh : ft q (A-B) h = 0) :
    ChannelsAt q (Sites t)ᶜ (Sites y) (bright k (insert h N)) (dark v (insert h N)) A B := by
  refine ⟨w.left,w.right,?_,?_,w.nontrivial⟩
  · rw [bright,Finset.insert_comm k h N]
    exact w.plus
  have hz := fill_zero (pop_zero w.minus u) hh
  rw [m.pop,dark,Finset.insert_comm h v N] at hz
  exact hz

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
