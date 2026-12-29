module

import Cyc22EraseSplitPower
public import Cyc22PaleyBandEightFifthThree

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenFive

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField SevenSix

open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Quartic
  renaming fermat → power_eleven

theorem cube_inj {x y : F} (h : x^3 = y^3) : x = y := by
  have hi (t : F) : (t^3)^7 = t := by
    calc
      _ = t^11*t^10 := by ring
      _ = t*t^10 := by rw [power_eleven]
      _ = t^11 := by ring
      _ = t := power_eleven t
  exact (hi x).symm.trans ((congrArg (fun z : F => z^7) h).trans (hi y))

theorem Three.nonzero (h : Three) (hs : h.total = 0) : h.second ≠ 0 := by
  intro he
  have ha := (h.roots h.a).mpr (h.mem.mpr (.inl rfl))
  have hb := (h.roots h.b).mpr (h.mem.mpr (.inr (.inl rfl)))
  rw [cubic,hs,he] at ha hb
  apply h.ab
  apply cube_inj
  linear_combination ha - hb

variable {K H N : Keys} {q : C22ProjectiveRoot}

/-- Translate all columns by minus the same mean. The signed entries
of N remain on their original channel throughout the change of basis. -/
theorem normalize (s : Sides K H N) (g : Circuit q K H N) :
    ∃ (z : F) (h n : Three), h.total = 0 ∧ H = move z h.sites ∧
      N = move z n.sites ∧ Sides K h.sites n.sites ∧ Circuit q K h.sites n.sites := by
  obtain ⟨u,hu⟩ := Three.order s.three
  have hh : H = move u.mean u.center.sites := hu.trans u.transport
  have hm : (move (-u.mean) N).card = 3 := by rw [move_card,s.minus]
  obtain ⟨n,hn⟩ := Three.order hm
  have hs : N = move u.mean n.sites := by rw [← hn,moved_back]
  refine ⟨u.mean,u.center,n,u.centered,hh,hs,⟨s.four,s.nz,u.center.card,n.card,?_⟩,?_⟩
  · have he := move_apart (z := -u.mean) s.apart
    rw [hh,undo_move,hn] at he
    exact he
  · rw [hh,hs] at g
    exact move_strip g

end SevenFive

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
