module

public import Cyc22DigitsLabelCentralFlatJetDuoRates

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

theorem one_cube {a : F} (ha : a ≠ 0)
    (he : cub y = a*(mean t-mean y)^3) : mean t = inverseCube a (cub y)+mean y :=
  sub_eq_iff_eq_add.mp (drift_cube ha he)

/-- One and the same pair of allowed means for all t.
The original y does not get scaled anew between omissions. -/
theorem rate_pair (hy : Clean y) (i : Fin 5) :
    ∃ d e : F, ∀ t : Labels, driftRate i y t → mean t = d ∨ mean t = e := by
  fin_cases i
  · exact ⟨mean y,mean y,fun _ h => .inl h⟩
  · obtain ⟨r,hr⟩ := two_roots (sqr y / (if (sqr y)^5 = 1 then 9 else 6))
    refine ⟨r+mean y,-r+mean y,fun t h => ?_⟩
    have hs := hr (mean t-mean y) (drift_radius (shape hy).1 h)
    exact hs.imp sub_eq_iff_eq_add.mp sub_eq_iff_eq_add.mp
  · refine ⟨inverseCube (-1) (cub y)+mean y,inverseCube (-8) (cub y)+mean y,?_⟩
    intro t he
    change cub y = (-1)*(mean t-mean y)^3 ∨ cub y = (-8)*(mean t-mean y)^3 at he
    exact he.imp (one_cube (a := -1) (by decide)) (one_cube (a := -8) (by decide))
  · refine ⟨inverseCube (-1) (cub y)+mean y,inverseCube (-5) (cub y)+mean y,?_⟩
    intro t he
    change cub y = (-1)*(mean t-mean y)^3 ∨ cub y = (-5)*(mean t-mean y)^3 at he
    exact he.imp (one_cube (a := -1) (by decide)) (one_cube (a := -5) (by decide))
  refine ⟨inverseCube 2 (cub y)+mean y,mean y,?_⟩
  intro t he
  exact Or.inl (one_cube (a := 2) (by decide) he)

/-- Existence of a common drift-rate index for all compatible clean triples. -/
abbrev ColumnRate (q : C22ProjectiveRoot) (u v h k : F) (N : Keys) :=
  ∃ i : Fin 5, ∀ {y t : Labels} {A B : Signal}, Clean y → Clean t →
    DuoAt q y t u v h k N A B → driftRate i y t

theorem rate_yields_pair (hy : Clean y) (hs : ColumnRate q u v h k N) :
    MeanPair q y u v h k N A B := by
  obtain ⟨i,hi⟩ := hs
  obtain ⟨d,e,hde⟩ := rate_pair hy i
  exact ⟨d,e,fun t ht w => hde t (hi hy ht w)⟩

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
