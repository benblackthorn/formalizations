module

public import Cyc22DigitsLabelCentralFlatQuadRecover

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

variable {q : C22ProjectiveRoot} {h r v a : F} {d : Bool} {T Y D : Keys}
  {y t : Quartet} {z : Four ℂ} {A B : Signal}

variable {p : Masks}

theorem marked_front (q : C22ProjectiveRoot) (hp : p ∈ certified) :
    p ∈ sectorMasks q 5 ∧ (lineBin q p).2 = 1 ∧
      ((lineBin q (other p)).2 = 1 → other p ∈ certified) := by
  obtain ⟨i,r,a,k,b,c,h,d,ha,rfl⟩ := certified_iff.mp hp
  have hx := slope_unit ha
  obtain ⟨hm,hg,hf,hw⟩ := card_paid q b c h d r hx i k
  refine ⟨hm,congrArg Prod.snd hg,?_⟩
  rw [hf]
  intro hu
  rw [impression,paired_grid]
  exact certified_hit _ _ _ (shift_clean r hx (tickets i k).1)
    (shift_clean r hx (cloud_clean i)) (hw hu)

/-- Certified masks whose opposite bin has second component different from one. -/
abbrev extra (q : C22ProjectiveRoot) :=
  certified.filter fun p => (lineBin q (other p)).2 ≠ 1

theorem extra_only (q : C22ProjectiveRoot) :
    Disjoint certified ((extra q).image other) := by
  apply Finset.disjoint_left.mpr
  intro p hp he
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp he
  exact (Finset.mem_filter.mp hu).2 (marked_front q hp).2.1

theorem exact_masks (q : C22ProjectiveRoot) :
    sectorMasks q 5 = certified ∪ (extra q).image other := by
  ext p
  rw [Finset.mem_union]
  constructor
  · intro hp
    rcases covered hp with hc|hc
    · exact .inl hc
    by_cases hn : (lineBin q (other (other p))).2 = 1
    · exact .inl ((other_twice p) ▸ (marked_front q hc).2.2 hn)
    exact .inr (Finset.mem_image.mpr
      ⟨other p,Finset.mem_filter.mpr ⟨hc,hn⟩,other_twice p⟩)
  rintro (hc|he)
  · exact (marked_front q hc).1
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp he
  exact other_sector (marked_front q (Finset.mem_filter.mp hu).1).1

/-- Bin value with a conditional contribution from the opposite mask. -/
abbrev pay (q : C22ProjectiveRoot) (f : Tariff) (p : Masks) :=
  f (lineBin q p) +
    if (lineBin q (other p)).2 ≠ 1 then f (lineBin q (other p)) else 0

theorem weight_reduction (q : C22ProjectiveRoot) (f : Tariff) (z : ℤ) :
    (∑ p ∈ sectorMasks q 5, taggedPrice q f z p) = ∑ p ∈ certified, pay q f p := by
  classical
  have hi : Function.Injective other := Function.LeftInverse.injective other_twice
  calc
    _ = ∑ p ∈ sectorMasks q 5, f (lineBin q p) := by
      exact Finset.sum_congr rfl fun p hp => by
        rw [taggedPrice,ite_eq_right (split_joint hp),add_zero]
    _ = _ := by
      rw [exact_masks,Finset.sum_union (extra_only q),Finset.sum_image hi.injOn,extra,
        Finset.sum_filter,← Finset.sum_add_distrib]

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
