module

import Cyc22SixSingleCircle
public import Cyc22PaleyBandEightHighInverse
public import Cyc22PaleyBandSevenSingleSolitary
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle
  renaming wave_separates → capWave_injective

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenSix

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField

open Polynomial IntegralJet

variable {q : C22ProjectiveRoot} {K : Keys}

/-- The high column is the aggregate of the exact N sites. -/
@[expose] def stripTable (u : IntegralDual K) (H N : Keys) : Table (↥H) (Fin 4) where
  body i t := row u i.val t.val
  high i := ∑ t ∈ N, row u i.val t

theorem strip_dependency {H N : Keys} (h : Circuit q K H N)
    (hc : K.card = 4) (u : IntegralDual K) : (stripTable u H N).dependent q := by
  obtain ⟨w,b,hb,he⟩ := h
  have hd : capWave q 1 - 1 ≠ 0 := by
    apply sub_ne_zero.mpr
    intro hh
    exact one_ne_zero (capWave_injective q (hh.trans (capWave_zero q).symm))
  refine ⟨fun t => w t.val,b,.inl hb,?_⟩
  intro i
  have hi : i.val < K.card := by rw [hc]; exact i.isLt
  let p := atInt (capWave q 1 - 1)
  change (∑ t : ↥H, p (row u i.val t.val)*w t.val) +
    p (∑ t ∈ N, row u i.val t)*b = 0
  rw [← Finset.sum_subtype H (fun _ => Iff.rfl) (fun t => p (row u i.val t)*w t),
    map_sum,Finset.sum_mul]
  apply mul_left_cancel₀ (pow_ne_zero i.val hd)
  dsimp only [p]
  rw [mul_zero,mul_add,wave_block q u hi H w,wave_block q u hi N (fun _ => b),
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [← Finset.mul_sum,← mul_add,he k hk,mul_zero]

end SevenSix

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
