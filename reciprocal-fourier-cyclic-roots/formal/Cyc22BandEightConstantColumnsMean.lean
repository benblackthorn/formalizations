module

public import Cyc22BandEightConstantRowsShore

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

noncomputable section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight
namespace ConstantColumns

open Legendre.Kary.Signed.C22PrimeNewton (primeFact)
attribute [local instance] primeFact
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows
  (level level_iff level_size different)

theorem dilation : ∃ d : K, d^5 = 1 ∧ d ≠ 1 := by
  by_contra h
  have hs : level 0 1 ⊆ ({1} : Finset K) := by
    intro d hd
    have eq : d^5 = 1 := by simpa only [sub_zero] using level_iff.mp hd
    rw [Finset.mem_singleton]
    by_contra n
    exact h ⟨d,eq,n⟩
  have c := Finset.card_le_card hs
  rw [level_size 0 (Or.inl rfl), Finset.card_singleton] at c
  omega

theorem centered_sum (a : K) (s : K) : (∑ x ∈ level a s, (x-a)) = 0 := by
  obtain ⟨d,e,n⟩ := dilation
  have hd : d ≠ 0 := by intro h; rw [h] at e; simp at e
  let f : K → K := fun x => a + d*(x-a)
  have hf (x : K) : f x - a = d*(x-a) := by dsimp [f]; ring
  have hi : Function.Injective f := by
    intro x y h
    have hm : d*(x-a) = d*(y-a) := by rw [← hf, ← hf, h]
    have he := mul_left_cancel₀ hd hm
    exact (sub_add_cancel x a).symm.trans
      ((congrArg (fun t : K => t+a) he).trans (sub_add_cancel y a))
  have him : (level a s).image f = level a s := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      rw [level_iff, hf, mul_pow, e, one_mul, level_iff.mp hx]
    · exact le_of_eq (Finset.card_image_of_injective _ hi).symm
  have he : (∑ x ∈ level a s, (x-a)) = d * (∑ x ∈ level a s, (x-a)) := by
    calc
      _ = ∑ x ∈ (level a s).image f, (x-a) := by rw [him]
      _ = ∑ x ∈ level a s, (f x-a) := by rw [Finset.sum_image hi.injOn]
      _ = _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun x _ => hf x)
  have hz : (d-1) * (∑ x ∈ level a s, (x-a)) = 0 := by
    rw [sub_mul,one_mul,← he,sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr n)

theorem class_sum (a : K) {s : K} (hs : s = 1 ∨ s = -1) :
    (∑ x ∈ level a s, x) = 5*a := by
  have h := centered_sum a s
  rw [Finset.sum_sub_distrib,Finset.sum_const,level_size a hs,nsmul_eq_mul] at h
  simpa using sub_eq_zero.mp h

theorem class_mean (a : K) {s : K} (hs : s = 1 ∨ s = -1) :
    (∑ x ∈ level a s, x) / 5 = a := by
  have n : (5 : K) ≠ 0 := by decide
  rw [div_eq_iff n,class_sum a hs,mul_comm]

theorem class_inverse {a b s t : K} (hs : s = 1 ∨ s = -1)
    (ht : t = 1 ∨ t = -1) (e : level a s = level b t) : a = b ∧ s = t := by
  have h : a = b := by rw [← class_mean a hs, e, class_mean b ht]
  subst b
  have hp : 0 < (level a s).card := by rw [level_size a hs]; omega
  obtain ⟨x,hx⟩ := Finset.card_pos.mp hp
  have hy : x ∈ level a t := by rw [← e]; exact hx
  exact ⟨rfl,(level_iff.mp hx).symm.trans (level_iff.mp hy)⟩

end ConstantColumns
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight

end
