module

public import Cyc22DigitsLabelCentralFlatQuadPinRecover

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (sign scale gauss_eval)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {p : Masks}

theorem measuredH (q : C22ProjectiveRoot) :
    p ∈ carriersH ↔ p ∈ sectorMasks q 6 ∧ p.2 ∈ pinsR := by
  rw [carriersH,Finset.mem_image]
  constructor
  · rintro ⟨s,he,rfl⟩
    obtain ⟨hs,hc⟩ := (measuredD q).mp he
    obtain ⟨⟨c,h,k⟩,hn,hv⟩ := Finset.mem_image.mp hc
    refine ⟨other_sector hs,Finset.mem_image.mpr ⟨(!c,h,k),pin_mem.mpr (pin_mem.mp hn),?_⟩⟩
    change pinC c h k = s.2 at hv
    change pinR (!c) h k = s.2ᶜ
    rw [← hv,pinC_flip]
  rintro ⟨hs,hc⟩
  obtain ⟨⟨c,h,k⟩,hn,hv⟩ := Finset.mem_image.mp hc
  refine ⟨other p,(measuredD q).mpr ⟨other_sector hs,?_⟩,other_twice _⟩
  refine Finset.mem_image.mpr ⟨(!c,h,k),pin_mem.mpr (pin_mem.mp hn),?_⟩
  change pinR c h k = p.2 at hv
  change pinC (!c) h k = p.2ᶜ
  rw [← hv,pinR_flip]

theorem separatedDH (q : C22ProjectiveRoot) : Disjoint carriersD carriersH :=
  Finset.disjoint_left.mpr fun _ hd hh =>
    Finset.disjoint_left.mp pins_apart ((measuredD q).mp hd).2 ((measuredH q).mp hh).2

/-- Union of the two punctured carrier families. -/
abbrev punctured := carriersD ∪ carriersH

theorem punctured_mem (q : C22ProjectiveRoot) :
    p ∈ punctured ↔ p ∈ sectorMasks q 6 ∧ p.2 ∈ pinsC ∪ pinsR := by
  rw [punctured,Finset.mem_union,measuredD q,measuredH q,Finset.mem_union,and_or_left]

theorem punctured_not_joint (q : C22ProjectiveRoot) (hp : p ∈ punctured) : ¬ Joint q p := by
  have hn {w : Masks} (hw : w ∈ carriersD) : ¬ Live q w := by
    obtain ⟨i,r,a,j,b,c,h,k,ha,hh,rfl⟩ := carriersD_mem.mp hw
    exact double_off hh (slope_unit ha) i j
  intro hj
  rcases Finset.mem_union.mp hp with hd|hh
  · exact hn hd hj.1
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hh
  exact hn hw ((other_twice w) ▸ hj.2)

/-- Bin contributions for a mask and its paired counterpart. -/
abbrev pinPay (q : C22ProjectiveRoot) (f : Tariff) (p : Masks) :=
  f (lineBin q p) + f (lineBin q (other p))

theorem pin_price (q : C22ProjectiveRoot) (f : Tariff) (z : ℤ) :
    (∑ p ∈ punctured, taggedPrice q f z p) = ∑ p ∈ carriersD, pinPay q f p := by
  classical
  have hi : Function.Injective other := Function.LeftInverse.injective other_twice
  calc
    _ = ∑ p ∈ punctured, f (lineBin q p) := by
      exact Finset.sum_congr rfl fun p hp => by
        rw [taggedPrice,ite_eq_right (punctured_not_joint q hp),add_zero]
    _ = _ := by
      rw [punctured,Finset.sum_union (separatedDH q),carriersH,Finset.sum_image hi.injOn,
        ← Finset.sum_add_distrib]

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
