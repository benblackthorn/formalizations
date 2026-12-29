module

public import Cyc22PaleyEightNoSpareThreeCofactor

import Mathlib.Data.ZMod.Basic

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
  renaming mount_card → band_size

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
  renaming mount → band

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.EightField

namespace NoSpare

open CentralFold CentralFold.TripleJets

open CentralFold.QuadJets CentralFold.QuadJets.Seven.Exterior

namespace ThreeCut

open FiveCut FourCut

open SevenOne.Balanced

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Seed
  renaming affine_inj → scale_injective

theorem ordered_disjoint (y : F) {k : F} (h : k ≠ 0) :
    Disjoint (band y k R) (band y (-k) R) := by
  rw [← reflect_band]
  have t : Disjoint R backwards := by
    rw [Finset.disjoint_iff_inter_eq_empty]
    decide
  refine Finset.disjoint_left.mpr ?_
  intro v l r
  obtain ⟨a,ha,ea⟩ := band_mem.mp l
  obtain ⟨b,hb,eb⟩ := band_mem.mp r
  have e : a = b := scale_injective y h (ea.trans eb.symm)
  exact Finset.disjoint_left.mp t ha (e.symm ▸ hb)

theorem nested (z l : F) : band z l T ⊆ band z l W := by
  intro v h
  obtain ⟨x,hx,e⟩ := band_mem.mp h
  exact band_mem.mpr ⟨x,Finset.mem_union.mpr (Or.inl hx),e⟩

theorem footprint (p : Ticket) :
    Panels (evenRow p) (oddRow p) (longKeys p) (shortKeys p) :=
  ⟨(band_size _ _ p.2.1.ne_zero R).trans (by decide),
    (band_size _ _ (neg_ne_zero.mpr p.2.1.ne_zero) R).trans (by decide),
    ordered_disjoint _ p.2.1.ne_zero,
    (band_size _ _ p.2.2.2.ne_zero W).trans (by decide),
    (band_size _ _ p.2.2.2.ne_zero T).trans (by decide),nested _ _⟩

theorem intersection {C D : Keys} (d : D ⊆ C) : C ∩ D = D := by
  ext x
  rw [Finset.mem_inter]
  exact ⟨And.right,fun h => ⟨d h,h⟩⟩

end ThreeCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
