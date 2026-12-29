module

public import Cyc22SixSinglePair

/-! Derive the four offset positions from the fifth-power partition. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {D : Finset F} {l : F}

theorem fifth_ne (hl : l ≠ 0) : l^5 ≠ -(l^5) := by
  intro h
  have he : (2 : F)*l^5 = 0 := by rw [two_mul, ← sub_neg_eq_add, ← h, sub_self]
  exact mul_ne_zero (by decide : (2 : F) ≠ 0) (pow_ne_zero 5 hl) he

theorem power_card (hl : l ≠ 0) (hd : PowerMask D l) : D.card = 4 := by
  let B := insert l D
  let N := B.image (fun x => -x)
  have hb (x : F) : x ∈ B ↔ x^5 = l^5 := completed hd x
  have hn (x : F) : x ∈ N ↔ x^5 = -(l^5) := by
    constructor
    · intro hx
      obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hx
      rw [show (-r)^5 = -(r^5) by ring, (hb _).mp hr]
    intro hx
    refine Finset.mem_image.mpr ⟨-x, ?_, neg_neg x⟩
    rw [hb, show (-x)^5 = -(x^5) by ring, hx, neg_neg]
  have hi : Disjoint B N := by
    refine Finset.disjoint_left.mpr ?_
    intro x h₁ h₂
    exact fifth_ne hl (((hb x).mp h₁).symm.trans ((hn x).mp h₂))
  have hu : B ∪ N = (Finset.univ : Finset F).erase 0 := by
    ext x
    simp only [Finset.mem_union, hb, hn, Finset.mem_erase, Finset.mem_univ, and_true]
    by_cases hx : x = 0
    · subst x
      have h := pow_ne_zero 5 hl
      simp [h.symm, (neg_ne_zero.mpr h).symm]
    by_cases h : x^5 = l^5
    · simp [h, hx]
    exact iff_of_true (.inr (opposite_fifth hx hl h)) hx
  have hh : N.card = B.card :=
    Finset.card_image_of_injective B (fun _ _ h => neg_inj.mp h)
  have hcard : Fintype.card F = 11 := ZMod.card 11
  have h₁ : B.card = D.card + 1 :=
    Finset.card_insert_of_notMem (fun h => ((hd l).mp h).2 rfl)
  have h₂ := congrArg Finset.card hu
  rw [Finset.card_union_of_disjoint hi, hh, h₁, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, hcard] at h₂
  omega

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle

end
