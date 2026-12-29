module

public import Cyc22PaleyFivePhysical
public import Cyc22PaleyLastColumn
public import Cyc22CapPhysical
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Lemmas

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

/-- Exchange changes the sign of the minority input. It is not a
transpose and does not move any point to a different residue. -/
theorem five_reorder {q : C22ProjectiveRoot} {X Y C D : Keys} {A B : Signal}
    (g : ChannelsAt q X Y C D A B) (hx : X.card = 4) (hy : Y.card = 1)
    (hc : max C.card D.card = 3) (hd : 5 ≤ C.card + D.card)
    (hp : Disjoint C D) : False := by
  by_cases h : C.card = 3
  · exact five_physical g hx hy h (by omega) hp
  · exact five_physical g.exchange hx hy (by omega) (by omega) hp.symm

theorem five_oriented {q : C22ProjectiveRoot} {U V : Shore}
    (hu : U.card = 5) (hv : 5 ≤ V.card)
    (hm : majority U = 4) (hl : majority V = 3) (hd : doubles V = 0)
    (hr : (c22OrderedFourierMinor q U V).rank < U.card) : False := by
  obtain ⟨A,B,g⟩ := physical_channels hr
  have h₀ := (key_majority U).trans hm
  have h₁ := (key_total U).trans hu
  have h₂ := (key_majority V).trans hl
  have h₃ := hv.trans (key_total V).symm.le
  have h₄ : Disjoint (keys V 0) (keys V 1) :=
    Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp ((key_inter V).trans hd))
  by_cases h : (keys U 0).card = 4
  · exact five_reorder g h (by omega) h₂ h₃ h₄
  · exact five_reorder g.swap (by omega) (by omega) h₂ h₃ h₄

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
