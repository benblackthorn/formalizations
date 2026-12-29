module

public import Cyc22DigitsLabelCentralFlatJetDuoUnit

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

/-- Indexed condition on the drift data of a pair of triples. -/
@[expose] def driftInput (i : Fin 5) (y t : Labels) : Prop :=
  match i.val with
  | 0 => mean t = mean y
  | 1 => rawDrift 8 2 0 y t
  | 2 => rawDrift 2 8 0 y t
  | 3 => rawDrift 5 5 1 y t
  | _ => rawDrift 5 5 9 y t

theorem input_rate (i : Fin 5) (hy : Clean y) (ht : Clean t) :
    driftInput i y t → driftRate i y t := by
  fin_cases i
  · exact id
  · exact first_drift hy ht
  · exact second_drift hy ht
  · exact third_drift hy ht
  exact fourth_drift hy ht

/-- Existence of a common drift-input index for all compatible clean triples. -/
abbrev ColumnJets (q : C22ProjectiveRoot) (u v h k : F) (N : Keys) :=
  ∃ i : Fin 5, ∀ {y t : Labels} {A B : Signal}, Clean y → Clean t →
    DuoAt q y t u v h k N A B → driftInput i y t

theorem column_rate (hs : ColumnJets q u v h k N) : ColumnRate q u v h k N := by
  obtain ⟨i,hi⟩ := hs
  exact ⟨i,fun hy ht w => input_rate i hy ht (hi hy ht w)⟩

/-- Column jet requirement for every double marking of a three-key set. -/
abbrev FiveJets (q : C22ProjectiveRoot) :=
  ∀ {u v h k : F} {N : Keys}, Duo u v h k N → N.card = 3 → ColumnJets q u v h k N

theorem jets_rates (hj : FiveJets q) : FiveRates q :=
  fun m hc => column_rate (hj m hc)

theorem jets_checkpoint (hj : FiveJets q) :
    SectorCheck q 4 ↔ (sectorMasks q 4).card = 338800 :=
  four_checkpoint (jets_rates hj)

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
