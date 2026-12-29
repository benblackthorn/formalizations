module

public import Cyc22ReverseMoments

/-! Only scalar factorization: no search over four-site sets. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {M N : Finset F}

private theorem square_value (x : F) :
    x^2 = 0 ∨ x^2 = 1 ∨ x^2 = 3 ∨ x^2 = 4 ∨ x^2 = 5 ∨ x^2 = 9 := by
  by_cases hx : x = 0
  · exact .inl (by simp [hx])
  right
  let z := x^2
  have hz : z^5 = 1 := by
    rw [show z^5 = x^10 by unfold z; ring]
    exact ZMod.pow_card_sub_one_eq_one hx
  have hp : (z-1)*((z-3)*((z-4)*((z-5)*(z-9)))) = 0 := by
    calc
      _ = z^5-1 + 11*(-2*z^4+16*z^3-58*z^2+93*z-49) := by ring
      _ = 0 := by rw [hz,show (11 : F) = 0 by decide]; ring
  simp only [mul_eq_zero,sub_eq_zero] at hp
  exact hp

theorem small_square (l : Layout M N) {x : F} (hx : x ∈ N) (hn : x ≠ 0) :
    x^2 = 3 ∨ x^2 = 4 ∨ x^2 = 5 ∨ x^2 = 9 := by
  have h := (l.cover x).mp (Finset.mem_union_right _ hx)
  have he : x^2 ≠ 1 := by
    intro e
    have hp : (x-1)*(x+1)=0 := by rw [show (x-1)*(x+1)=x^2-1 by ring,e,sub_self]
    rcases mul_eq_zero.mp hp with ha | ha
    · exact h.1 (sub_eq_zero.mp ha)
    exact h.2 (eq_neg_of_add_eq_zero_left ha)
  exact ((square_value x).resolve_left (pow_ne_zero 2 hn)).resolve_left he

theorem opposite_pair (l : Layout M N) (hs : (∑ x ∈ N, x^2) = (4 : F)) :
    ∃ a : F, a ∈ N ∧ -a ∈ N ∧ a ≠ -a := by
  by_contra h
  have hi : Set.InjOn (fun x : F => x^2) (N : Set F) := by
    intro x hx y hy he
    change x^2 = y^2 at he
    have hz : (x-y)*(x+y) = 0 := by rw [show (x-y)*(x+y) = x^2-y^2 by ring,he,sub_self]
    rcases mul_eq_zero.mp hz with h₀ | h₀
    · exact sub_eq_zero.mp h₀
    have h₁ := eq_neg_of_add_eq_zero_left h₀
    by_contra bad
    exact h ⟨y,hy,h₁ ▸ hx,fun e => bad (h₁.trans e.symm)⟩
  let S : Finset F := {0,3,4,5,9}
  let R := N.image (fun x => x^2)
  have hsub : R ⊆ S := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    simp only [S,Finset.mem_insert,Finset.mem_singleton]
    by_cases he : y = 0
    · exact .inl (by simp [he])
    exact .inr (small_square l hy he)
  have hc : (S \ R).card = 1 := by
    have hR : R.card = 4 := (Finset.card_image_iff.mpr hi).trans l.small
    rw [Finset.card_sdiff_of_subset hsub,hR,show S.card = 5 by unfold S; decide]
  obtain ⟨z,hz⟩ := Finset.card_eq_one.mp hc
  have hm : z ∈ S \ R := by rw [hz]; simp
  have ht : (∑ i ∈ S, i) = (10 : F) := by unfold S; decide
  have hh : (∑ i ∈ R, i) = 4 := by unfold R; rw [Finset.sum_image hi]; exact hs
  have hu : z + 4 = (10 : F) := by
    have hp := Finset.sum_sdiff hsub (f := fun i => i)
    rwa [hz,Finset.sum_singleton,hh,ht] at hp
  have he : z = 6 := add_right_cancel (hu.trans (by decide : (10 : F) = 6+4))
  have hno : (6 : F) ∉ S := by unfold S; decide
  exact hno (he ▸ (Finset.mem_sdiff.mp hm).1)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse

end
