module

public import Cyc22DigitsLabelCentralFlatJetDuoRead
import Mathlib.Data.Finset.Card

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

variable {q : C22ProjectiveRoot} {U V : Shore} {r : Word}
  {X Y C D : Keys} {A B : Signal}

theorem equal_sizes_forbidden (hu : U.card = V.card) (he : bandMinority U = bandMinority V)
    (hr : WordOn q U V r) : False := by
  have h := hr.positive
  rw [loss_sites,equal_minority_rank q U V hu he,sub_self] at h
  exact lt_irrefl _ h

/-- The rank theorem uses these actual masks, not an
auxiliary orientation of a formal size profile. -/
theorem equal_sides_forbidden (b c : Bool) (hd : D.card ≤ C.card)
    (hx : X.card = C.card) (hy : Y.card = D.card)
    (hr : WordOn q (place b X Y) (place c C D) r) : False := by
  obtain ⟨ha,hb,_⟩ := place_data b (by omega : Y.card ≤ X.card)
  obtain ⟨hf,hg,_⟩ := place_data c hd
  have ht : (place b X Y).card = (place c C D).card := by rw [ha,hf,hx,hy]
  exact equal_sizes_forbidden ht (hb.trans (hy.trans hg.symm)) hr

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
