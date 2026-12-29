module

public import Cyc22PaleySevenFiveTwoLayer

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SixField
  renaming normD → ends

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.SevenField

namespace FiveSide

/-- Return the actual ordered-channel solution. The positive and
negative zero sets retain the same centre and opposite scales.
In the double case both equations hold at the common site. -/
theorem original_channels (q : C22ProjectiveRoot) (y z : F) {d l : F}
    (hd : d ≠ 0) (hl : l ≠ 0) (b : Bool) :
    ChannelsAt q (liftRows y d cross) (SixField.shorter y d) (red b z l) (blue b z l)
      (install q y d z cross (mono q (d*l) b)) (install q y d z ends duo) := by
  rw [← ends_read]
  refine ⟨onRows q y z hd _ _,onRows q y z hd _ _,?_,?_,fun e => duo_live q y z hd e.2⟩
  · intro x hx
    rw [red_as_image] at hx
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx
    rw [ft_add,Pi.add_apply,onSite q y z hd,onSite q y z hd,mono_sum,duo_sum,
      ← mul_add,arm_hit q (mul_ne_zero hd hl) b ht,mul_zero]
  intro x hx
  rw [blue,red_as_image] at hx
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx
  rw [show z+t*(-l) = z+(-t)*l by ring,ft_sub,Pi.sub_apply,
    onSite q y z hd,onSite q y z hd,mono_sum,duo_sum,
    ← mul_sub,reflected_hit q (mul_ne_zero hd hl) b ht,mul_zero]

theorem slot_channels (q : C22ProjectiveRoot) (y z : F) {d l : F}
    (hd : d ≠ 0) (hl : l ≠ 0) (b c : Bool) :
    ∃ A B, ChannelsAt q
      (keys (slot b (liftRows y d cross) (SixField.shorter y d)) 0)
      (keys (slot b (liftRows y d cross) (SixField.shorter y d)) 1)
      (keys (pack (red c z l) (blue c z l)) 0)
      (keys (pack (red c z l) (blue c z l)) 1) A B := by
  have h := original_channels q y z hd hl c
  have s₀ : ∀ M N : Keys, slot false M N = pack N M := fun _ _ => rfl
  have s₁ : ∀ M N : Keys, slot true M N = pack M N := fun _ _ => rfl
  cases b
  · simp only [s₀,pack_even,pack_odd]
    exact ⟨_,_,h.swap⟩
  simp only [s₁,pack_even,pack_odd]
  exact ⟨_,_,h⟩

end FiveSide

end C22Incidence.SevenField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
