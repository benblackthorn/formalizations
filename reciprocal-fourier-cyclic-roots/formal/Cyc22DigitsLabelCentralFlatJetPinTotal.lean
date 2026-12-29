module

public import Cyc22DigitsLabelCentralFlatJetPinRead

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

theorem pinC_per (q : C22ProjectiveRoot) (f : Tariff) (w : ℤ) (b : Bool)
    (V : Shore) (hv : V ∈ pinsC) :
    (∑ Y ∈ trays, charges q f w b V Y) = 165*f (0,1)+1980*f (2,1) := by
  obtain ⟨⟨c,h,t⟩,hm,rfl⟩ := Finset.mem_image.mp hv
  have he (e : Bool) := batch_sum (charges q f w b (pinC c h t)) e
    (cCost e f) (fun p hp => c_only q f w b c (pin_mem.mp hm) hp)
  rw [← trays_split,Finset.sum_union batch_apart,he true,he false,c_charge,c_charge]
  norm_num; ring

theorem pinR_per (q : C22ProjectiveRoot) (f : Tariff) (w : ℤ) (b : Bool)
    (V : Shore) (hv : V ∈ pinsR) :
    (∑ Y ∈ trays, charges q f w b V Y) = 1210*f (0,0)+935*f (1,0) := by
  obtain ⟨⟨c,h,t⟩,hm,rfl⟩ := Finset.mem_image.mp hv
  have he (e : Bool) := batch_sum (charges q f w b (pinR c h t)) e
    (rCost e false f) (fun p hp => r_only q f w b c (pin_mem.mp hm) hp)
  rw [← trays_split,Finset.sum_union batch_apart,he true,he false,r_sym_charge,r_skew_hole]
  norm_num; ring

theorem pinC_total (q : C22ProjectiveRoot) (f : Tariff) (w : ℤ) :
    (∑ m ∈ restrictTwo q pinsC, taggedPrice q f w m) =
      72600*f (0,1)+871200*f (2,1) := by
  rw [ledger_total q pinsC f w _ (pinC_per q f w),pinsC_size]
  norm_num; ring

theorem pinR_total (q : C22ProjectiveRoot) (f : Tariff) (w : ℤ) :
    (∑ m ∈ restrictTwo q pinsR, taggedPrice q f w m) =
      532400*f (0,0)+411400*f (1,0) := by
  rw [ledger_total q pinsR f w _ (pinR_per q f w),pinsR_size]
  norm_num; ring

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
