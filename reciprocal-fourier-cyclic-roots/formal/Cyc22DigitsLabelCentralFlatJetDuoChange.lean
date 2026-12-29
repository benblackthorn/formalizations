module

public import Cyc22DigitsLabelCentralFlatJetDuoLabels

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

variable {u v h k : F} {N : Keys}

theorem Duo.fill (m : Duo u v h k N) : insert h (highSide h k N) = bright k N := by
  ext x
  rw [Finset.mem_insert,high_mem,bright,Finset.mem_compl,Finset.mem_insert,not_or]
  constructor
  · rintro (rfl|hx)
    · exact ⟨m.hk,m.hn⟩
    exact hx.2
  intro hx
  by_cases he : x = h
  · exact Or.inl he
  exact Or.inr ⟨he,hx⟩

theorem Duo.pop (m : Duo u v h k N) : (lowSide u v N).erase u = dark v N := by
  ext x
  rw [Finset.mem_erase,low_mem,dark,Finset.mem_insert]
  constructor
  · exact fun e => e.2.resolve_left e.1
  intro e
  refine ⟨?_,.inr e⟩
  rintro rfl
  exact e.elim m.uv m.un

theorem Duo.up (m : Duo u v h k N) :
    (insert h (highSide h k N)).erase u = bright k (insert u N) := by
  rw [m.fill]
  ext x
  simp only [bright,Finset.mem_erase,Finset.mem_compl,Finset.mem_insert,not_or]
  exact and_left_comm

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
