module

import Cyc22BandEight54Words
public import Cyc22BandSevenMajorityFiveTicket
public import Cyc22BandSevenMajorityFiveJoint
import Mathlib.Data.Fintype.Prod

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour.Ticket
  (outer)

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive

open scoped BigOperators
open AdjFold.Twelve
open AdjFold.Twelve.DoubleIndex (material slices by_keys fork)
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

noncomputable section

open BandEight.NoHole64 (mount mount_injective short_unique sectionSteps)
open BandEight.NoHole64.FullSigned (mount_comp)

namespace Ticket

/-- The larger layer determines its bit on each shore. The unordered
row dyad recovers its chosen half-step. The four-set sum recovers the
column center even when the centered triple also sums to zero. -/
theorem pair_injective : Function.Injective pair := by
  intro w v eq
  have h : w.row = v.row := congrArg Prod.fst eq
  have g : w.col = v.col := congrArg Prod.snd eq
  have a : w.α = v.α := by
    rcases fork w.α v.α with e | e
    · exact e
    · have bad := w.long_size
      rw [h,e,v.short_size] at bad
      exact ((by decide : (2 : ℕ) ≠ 5) bad).elim
  have b : w.β = v.β := by
    rcases fork w.β v.β with e | e
    · exact e
    · have bad := w.quartet_size
      rw [g,e,v.triple_size] at bad
      exact ((by decide : (3 : ℕ) ≠ 4) bad).elim
  have dy := w.short
  rw [h,a,v.short] at dy
  obtain ⟨z,u⟩ := short_unique w.section_mem v.section_mem dy.symm
  have co := w.sum_quartet
  rw [g,b,v.sum_quartet] at co
  have c := mul_left_cancel₀ (by decide : (4 : K) ≠ 0) co.symm
  have l := w.long
  have p := w.quartet
  have n := w.triple
  rw [h,a,v.long,z,u] at l
  rw [g,b,v.quartet,c] at p
  rw [g,b,v.triple,c] at n
  have r : rid w.2 = rid v.2 := long_injective (mount_injective _ _ v.step_ne l.symm)
  have same := packed_injective r (outer p.symm)
    (outer n.symm)
  exact Prod.ext (Prod.ext a (Prod.ext z (Prod.ext (Subtype.ext u) (Prod.ext b c)))) same

theorem count : Fintype.card Ticket = 629200 := by
  unfold Ticket
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,
    Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_coe,
    show Fintype.card K = 11 by simp [K,ZMod.card],
    show sectionSteps.card = 5 by decide]

end Ticket

theorem no_missed (q : C22ProjectiveRoot) {U V : Shore} (h : (U,V) ∈ raw q) :
    ∃ w : Ticket, w.pair = (U,V) := by
  obtain ⟨α,β,z,u,c,d,l,us,hd,hl,hs,hp,hn⟩ := forced_joint q h
  obtain ⟨i,li,p,n⟩ := lift_covers l c d hd
  let w : Ticket := ((α,z,⟨u,us⟩,β,c),i)
  refine ⟨w,Prod.ext (by_keys ?_) (by_keys ?_)⟩
  · intro e
    rcases fork e α with rfl | rfl
    · change keys w.row w.α = _
      rw [w.long,hl]
      change mount z u (longSet (address (label i)).2) = _
      rw [li]
    · exact w.short.trans hs.symm
  · intro e
    rcases fork e β with rfl | rfl
    · exact w.quartet.trans (p.trans hp.symm)
    · exact w.triple.trans (n.trans hn.symm)

theorem no_extra (q : C22ProjectiveRoot) (w : Ticket) : w.pair ∈ raw q := by
  obtain ⟨hu,five,_⟩ := w.row_shape
  obtain ⟨hv,four,_⟩ := w.col_shape
  have pos := joint_positive q w.α w.β w.z w.u w.c (slope w.2) (label w.2)
    w.section_mem (slope_ne _) hu hv w.fits w.long w.short w.quartet w.triple
  exact Finset.mem_filter.mpr ⟨pos,five,four⟩

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive
