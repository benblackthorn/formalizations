module

import Cyc22BandEight64FullSignedScale
public import Cyc22BandSevenMajorityFiveCenter
public import Cyc22BandSevenMajorityFiveAddress
import Cyc22BandSevenMajorityFiveRejection
import Cyc22BandSevenMajorityFiveAcceptance

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
  renaming wave_primitive → generator_primitive

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive

open scoped BigOperators
open AdjFold.Twelve
open AdjFold.Twelve.DoubleIndex (material slices by_keys fork)
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

noncomputable section

open BandEight.NoHole64 (mount shortPair sectionSteps section_steps)
open BandEight.NoHole64.FullSigned (mount_comp)

/-- Pull a positive physical label across the *same* determinant
equivalence twice: first in the centered dictionary, then in the
orbit representative at the corrected root. -/
theorem forced_joint (q : C22ProjectiveRoot) {U V : Shore} (h : (U,V) ∈ raw q) :
    ∃ α β : Fin 2, ∃ z u c d : K, ∃ l : Fin 30,
      u ∈ sectionSteps ∧ d ≠ 0 ∧
      keys U α = mount z u (longSet (address l).2) ∧
      keys U (opp α) = shortPair z u ∧
      keys V β = mount c d (left (address l).1) ∧
      keys V (opp β) = mount c d (right (address l).1) := by
  obtain ⟨hu,hv,five,four,fit,cap,_⟩ := raw_data q h
  obtain ⟨α,z,u,us,r,hl,hs⟩ := row_parameters hu five
  obtain ⟨β,c,d,i,j,hd,hp,hn,room⟩ := column_parameters hv four cap
  have ne := ((section_steps u).mp us).1
  have pos : (U,V) ∈ positiveSites q 7 7 := (Finset.mem_filter.mp h).1
  have hz := (physical_iff q α β z u c d r (originalColumn i j) hu hv fit hl hs
    (by rw [original_pos]; exact hp) (by rw [original_neg]; exact hn)).mp pos
  obtain ⟨k,e,he,P,N⟩ := orbit_of_zero (generator_primitive q ne hd) r i j room hz
  rw [P,mount_comp] at hp
  rw [N,mount_comp] at hn
  have hslope := mul_ne_zero hd he
  have hw := (physical_iff q α β z u c (d*e) r (columns k) hu hv fit hl hs hp hn).mp pos
  obtain ⟨l,eq⟩ := address_of_zero (generator_primitive q ne hslope) k r hw
  refine ⟨α,β,z,u,c,d*e,l,us,hslope,?_⟩
  rw [eq]
  exact ⟨hl,hs,hp,hn⟩

/-- No overlap or rank premise beyond the original Fits predicate.
All thirty addresses have actual cyclic kernels. -/
theorem joint_positive (q : C22ProjectiveRoot) {U V : Shore} (α β : Fin 2)
    (z u c d : K) (l : Fin 30) (us : u ∈ sectionSteps) (hd : d ≠ 0)
    (hu : U.card = 7) (hv : V.card = 7) (fit : Fits (U,V))
    (hl : keys U α = mount z u (longSet (address l).2))
    (hs : keys U (opp α) = shortPair z u)
    (hp : keys V β = mount c d (left (address l).1))
    (hn : keys V (opp β) = mount c d (right (address l).1)) :
    (U,V) ∈ positiveSites q 7 7 := by
  apply (physical_iff q α β z u c d (address l).2 (B l) hu hv fit hl hs hp hn).mpr
  exact accepted (generator_primitive q ((section_steps u).mp us).1 hd) l

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive
