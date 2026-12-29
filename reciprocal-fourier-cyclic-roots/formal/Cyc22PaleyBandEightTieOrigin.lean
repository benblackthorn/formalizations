module

public import Cyc22PaleyBandEightTieInverse
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenFour

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField SevenSix SevenFive

open BandSeven.Parity

variable {q : C22ProjectiveRoot} {K H N : Keys}

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.Parity
  renaming panel_of_card → panel_order

theorem tie_normalize (s : Tableau K H N) (g : Circuit q K H N) :
    ∃ (z : F) (h : Three) (n : Panel), h.total = 0 ∧ H = move z h.sites ∧
      N = move z n.points ∧ Tableau K h.sites n.points ∧ Circuit q K h.sites n.points := by
  obtain ⟨u,hu⟩ := Three.order s.three
  have hh : H = move u.mean u.center.sites := hu.trans u.transport
  have hm : (move (-u.mean) N).card = 4 := by rw [move_card,s.minus]
  obtain ⟨n,hn⟩ := panel_order hm
  have hs : N = move u.mean n.points := by rw [← hn,moved_back]
  refine ⟨u.mean,u.center,n,u.centered,hh,hs,⟨s.four,s.nz,u.center.card,n.card,?_⟩,?_⟩
  · have he := move_apart (z := -u.mean) s.apart
    rw [hh,undo_move,hn] at he
    exact he
  · rw [hh,hs] at g
    exact move_strip g

end SevenFour

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
