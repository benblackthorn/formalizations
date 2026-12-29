module

public import Cyc22PaleyBandEightTieAxial
import Mathlib.Data.Finset.Card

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

variable {K H N : Keys} {q : C22ProjectiveRoot} {T : Masks}

theorem recover_axis (d : Tableau K H N) (g : Circuit q K H N)
    (h₀ : (∑ t ∈ K, t) = 0) :
    ∃ (z : F) (I : Radii) (i : Fin 5) (J : Radii), I.card = 2 ∧
      J.card = 2 ∧ i ∉ J ∧ K = spread I ∧ H = move z (axial i) ∧ N = move z (spread J) := by
  obtain ⟨z,h,n,hs,rfl,rfl,s,v⟩ := tie_normalize d g
  obtain ⟨p,rfl⟩ := panel_order s.four
  have hp : p.total = 0 := (p.sum (fun t => t)).symm.trans h₀
  obtain ⟨he,hz,hh,hn⟩ := even_cut s hs hp (actual_law s.nz hs v)
  obtain ⟨I,hI,hk⟩ := read_spread he s.nz s.four
  obtain ⟨i,hi⟩ := read_axial hh hz s.three
  have hv : 0 ∉ n.points := fun e => Finset.disjoint_left.mp s.apart hz e
  obtain ⟨J,hJ,hj⟩ := read_spread hn hv s.minus
  have hd := s.apart
  rw [hi,hj] at hd
  exact ⟨z,I,i,J,hI,hJ,axial_avoid.mp hd,hk,by rw [hi],by rw [hj]⟩

theorem center_on_masks :
    T ∈ centerPart q ↔
      ∃ (y z : F) (b : Bool) (I : Radii) (i : Fin 5) (J : Radii),
        I.card = 2 ∧ J.card = 2 ∧ i ∉ J ∧
        T = labels y b false (spread I) (move z (axial i)) (move z (spread J)) := by
  rw [center_range]
  constructor
  · rintro ⟨y,b,K,H,N,he,d,g,h₀⟩
    obtain ⟨z,I,i,J,hI,hJ,hi,rfl,rfl,rfl⟩ := recover_axis d g h₀
    exact ⟨y,z,b,I,i,J,hI,hJ,hi,he⟩
  · rintro ⟨y,z,b,I,i,J,hI,hJ,hi,rfl⟩
    exact ⟨y,b,_,_,_,rfl,axial_supply q z hI hJ hi⟩

end SevenFour

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
