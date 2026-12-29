module

public import Cyc22ReverseQuarticMean
public import Cyc22ReverseQuarticCentred

/-! Read both centred quartics on the three short-only keys to identify all but the constant. -/

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence (root_product_zero)

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common
namespace Quartic

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {R S C D : Keys} {p : F}

theorem twins (c : Chart R S C D) (h : Forcing (R ∪ S)ᶜ (S.erase 0) D p)
    {m : F} (hx : (∑ x ∈ R.erase 0, x) = 4*m) (hs : (∑ x ∈ S, x) = 4*m) :
    ∃ a b f g : F, (∀ z : F, rootProduct (R.erase 0) (z+m) = z^4 + a*z^2 + b*z + f) ∧
      (∀ z : F, rootProduct S (z+m) = z^4 + a*z^2 + b*z + g) := by
  obtain ⟨a,b,f,hf⟩ := four_form c.long_only hx
  obtain ⟨a',b',g,hg⟩ := four_form c.four hs
  have diff (x : F) (hx' : x ∈ S.erase 0) :
      (a-a')*(x-m)^2 + (b-b')*(x-m) = rootProduct (R.erase 0) x - (f-g) := by
    have h₁ := hf (x-m)
    have h₂ := hg (x-m)
    rw [sub_add_cancel] at h₁ h₂
    rw [root_product_zero (Finset.mem_erase.mp hx').2] at h₂
    linear_combination h₂ - h₁
  have eq := constant_three c.short_only m (a-a') (b-b') (by
    intro x k y l
    rw [diff x k, diff y l, level c h k l])
  obtain rfl := sub_eq_zero.mp eq.1
  obtain rfl := sub_eq_zero.mp eq.2
  exact ⟨_,_,f,g,hf,hg⟩

theorem field_product (c : Chart R S C D) (x : F) :
    rootProduct (R.erase 0) x * rootProduct S x * rootProduct (R ∪ S)ᶜ x = 0 := by
  have hm : x ∈ ((R ∪ S)ᶜ ∪ R.erase 0) ∪ S := by
    rw [(row_split c).2.2]
    exact Finset.mem_univ _
  rw [Finset.mem_union,Finset.mem_union] at hm
  rcases hm with (h|h)|h
  · rw [root_product_zero h, mul_zero]
  · rw [root_product_zero h, zero_mul, zero_mul]
  · rw [root_product_zero h, mul_zero, zero_mul]

end Quartic
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common
end
