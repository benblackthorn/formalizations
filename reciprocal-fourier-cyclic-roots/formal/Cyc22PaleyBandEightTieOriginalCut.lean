module

public import Cyc22PaleyBandEightTieReadCenter

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.Parity
  renaming panel_of_card → panel_order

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

variable {K H N : Keys} {q : C22ProjectiveRoot}

theorem tie_offset_necessary (d : Tableau K H N) (g : Circuit q K H N)
    (hn : (∑ t ∈ K, t) ≠ 0) :
    ∃ (s z u v : F), s ≠ 0 ∧ Opposed u v ∧ H = move z (holes u v) ∧
      N = move z (removeFifth v) ∧
      (K = removeFifth (-s) ∨ (K = exceptional s ∧ v = -u)) := by
  obtain ⟨w,h,n,hs,rfl,rfl,ht,hg⟩ := tie_normalize d g
  obtain ⟨p,rfl⟩ := panel_order d.four
  have he : (∑ t ∈ p.points, t) = p.total := p.sum (fun x => x)
  rw [he] at hn
  obtain ⟨a,e,sg,ha⟩ := offset_cut hs ht (actual_law ht.nz hs hg) hn
  obtain ⟨u,v,hh,hH,hN⟩ := extract_marks d (sg.transport w)
  refine ⟨p.total,w+a,u,v,hn,hh,hH,hN,?_⟩
  rcases ha with hu|⟨hu,rfl⟩
  · exact .inl hu
  rw [add_zero] at hH
  have hw := move_inj hH
  have hsum : (∑ t ∈ h.sites, t) = h.total := h.sum (fun x => x)
  rw [hw,hh.hole_sum,hs] at hsum
  exact .inr ⟨hu,by linear_combination hsum⟩

end SevenFour

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
