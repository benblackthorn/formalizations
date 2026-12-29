module

public import Cyc22SquareTenPinning
public import Cyc22DigitsLabelCentralFlatQuadSevenDecode

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (Sides sides cover)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Seven

open Unwind

variable {s t : Tile} {K L A B : Keys} {a d x w : F}

/-- All nonzero scales or the five representatives up to sign. -/
abbrev allowed (e : Bool) : Keys :=
  if e then Finset.univ.erase 0 else {1,2,3,4,5}

export Cyc22.Rect.Grading.Regular.Singleton.Decade (spanCount)

theorem allowed_size (e : Bool) : (allowed e).card = spanCount e := by
  cases e <;> decide +kernel

theorem allowed_unit {e : Bool} (ha : a ∈ allowed e) : a ≠ 0 := by
  rintro rfl
  cases e <;> revert ha <;> decide +kernel

theorem narrow_unique :
    ∀ a ∈ allowed false, ∀ d ∈ allowed false, a^2 = d^2 → a = d := by decide +kernel

/-- Recover both ordered parameters. No assertion that any
omitted slope gives a duplicate is needed for a lower bound. -/
theorem recover_parameters {e : Bool} (hk : HasSize K) (hl : HasSize L)
    (hq : turn K 2 ≠ 0) (he : e = true → axis K L ≠ 0)
    (ha : a ∈ allowed e) (hd : d ∈ allowed e)
    (hi : changeKeys x a K = changeKeys w d K)
    (hj : changeKeys x a L = changeKeys w d L) : x = w ∧ a = d := by
  have ua := allowed_unit ha
  have ud := allowed_unit hd
  have hs : a = d := by
    cases e
    · apply narrow_unique a ha d hd
      apply mul_right_cancel₀ hq
      rw [← move_turn x ua hk 2,hi,move_turn w ud hk]
    apply mul_right_cancel₀ (he rfl)
    rw [← move_axis x ua hk hl,hi,hj,move_axis w ud hk hl]
  have ht : x + a * mid K = w + d * mid K := by
    rw [← move_mid x ua hk,hi,move_mid w ud hk]
  rw [hs] at ht
  exact ⟨add_right_cancel ht,hs⟩

/-- Two orientation bits with two affine coordinate pairs. -/
abbrev Spin := Bool × Bool × F × F × F × F

/-- Allowed orientations, translations and scales of an indexed tile. -/
abbrev box (k : Hand) : Finset Spin :=
  (Finset.univ : Finset Bool) ×ˢ ((Finset.univ : Finset Bool) ×ˢ
    ((Finset.univ : Keys) ×ˢ ((Finset.univ : Keys) ×ˢ
     (allowed (modes k.1).1 ×ˢ allowed (modes k.1).2))))

/-- Mask image of the oriented tile with a specified parameter tuple. -/
abbrev showAt (k : Hand) (p : Spin) :=
  (hand k).image p.1 p.2.1 p.2.2.1 p.2.2.2.2.1 p.2.2.2.1 p.2.2.2.2.2

theorem in_box {k : Hand} {p : Spin} :
    p ∈ box k ↔ p.2.2.2.2.1 ∈ allowed (modes k.1).1 ∧
      p.2.2.2.2.2 ∈ allowed (modes k.1).2 := by
  simp only [box,Finset.mem_product,Finset.mem_univ,true_and]

theorem box_active (q : C22ProjectiveRoot) (k : Hand) {p : Spin} (hp : p ∈ box k) :
    showAt k p ∈ sectorMasks q 7 :=
  positive q k _ _ _ _ (allowed_unit (in_box.mp hp).1) (allowed_unit (in_box.mp hp).2)

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
