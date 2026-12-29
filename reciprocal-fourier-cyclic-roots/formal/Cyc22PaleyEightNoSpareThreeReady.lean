module

public import Cyc22PaleyEightNoSpareThreeObserved

public section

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

/-- Both zero means, and one omitted label fixed to determine scale.
The second row mean is *not* an assumption. -/
structure Ready (X Y C D : Keys) : Prop extends Panels X Y C D where
  x0 : tot X = 0
  d0 : tot D = 0
  miss : (1 : F) ∈ missing X Y

variable {X Y C D : Keys}

theorem Panels.pivot (f : Panels X Y C D) (y : F) :
    ∃ w ∈ missing X Y, w ≠ y := by
  obtain ⟨l,i,e⟩ := pack_three f.omitted
  rw [← e]
  by_cases a : l 0 = y
  · exact ⟨l 1,in_sites l 1,fun b => i.1 (a.trans b.symm)⟩
  exact ⟨l 0,in_sites l 0,a⟩

/-- Center the first row and the short frequency layer by actual
field averages. One omitted row away from the center always exists. -/
theorem Panels.normalize (f : Panels X Y C D) :
    ∃ k : Chart, Ready (pullKeys k.row X) (pullKeys k.row Y)
      (pullKeys k.col C) (pullKeys k.col D) := by
  let y := tot X/4
  let z := tot D/3
  obtain ⟨w,hw,h⟩ := f.pivot y
  let k : Chart := ⟨y,w-y,sub_ne_zero.mpr h,z⟩
  refine ⟨k,f.pull k,?_,?_,?_⟩
  · rw [row_total,f.x,Nat.cast_ofNat]
    change (tot X-4*y)/(w-y) = 0
    rw [show 4*y = tot X from mul_div_cancel₀ _ (by decide : (4:F) ≠ 0),sub_self,zero_div]
  · rw [col_total,f.d,Nat.cast_ofNat]
    change (w-y)*(tot D-3*z) = 0
    rw [show 3*z = tot D from mul_div_cancel₀ _ (by decide : (3:F) ≠ 0),sub_self,mul_zero]
  rw [missing,pull_missing,pull_mem,Chart.row_at]
  change y+(w-y)*1 ∈ missing X Y
  rw [show y+(w-y)*1 = w by ring]
  exact hw

theorem triple_zero {m : CentralFold.TripleJets.Labels} (h : Clean m) (e : tot (Sites m) = 0) :
    center3 m = 0 := by
  rw [tot,Seven.Low.total,three_sum h,← add_assoc] at e
  exact e

theorem Ready.omission_center (k : Ready X Y C D) (z : tot Y = 0)
    {m : CentralFold.TripleJets.Labels} (hm : Clean m) (e : Sites m = missing X Y) :
    center3 m = 0 := by
  have a := k.toPanels.totals
  rw [k.x0,z,zero_add,zero_add,← e] at a
  exact triple_zero hm a

end ThreeCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
