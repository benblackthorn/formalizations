module

public import Cyc22PaleyBandSevenSingleExceptional
import Mathlib.Data.Finset.Image

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace Single

open SevenField

namespace Factor

open SixField

/-- The scaling here is on the actual five keys. It is not a choice
of character and has no multiplicity quotient. -/
theorem scaled {r : Five} (hc : r.keys.card = 5) (hz : 0 ∉ r.keys)
    (hs : r.sym1 id ≠ 0) (ht : r.sym2 id = (r.sym1 id)^2) :
    r.keysᶜ = fan.image (fun x => r.sym1 id * x) := by
  let s := r.sym1 id
  let f : F → F := fun x => s⁻¹*x
  have hi : Function.Injective f := fun _ _ h => mul_left_cancel₀ (inv_ne_zero hs) h
  have h₁ : (r.map f).sym1 id = 1 := by
    calc
      _ = s⁻¹*r.sym1 id := by simp only [Five.map,Five.sym1,id_eq,f]; ring
      _ = 1 := inv_mul_cancel₀ hs
  have h₂ : (r.map f).sym2 id = 1 := by
    calc
      _ = (s⁻¹)^2*r.sym2 id := by simp only [Five.map,Five.sym2,id_eq,f]; ring
      _ = (s⁻¹*s)^2 := by rw [ht,mul_pow]
      _ = 1 := by rw [inv_mul_cancel₀ (show s ≠ 0 from hs),one_pow]
  have hm : (r.map f).keys.card = 5 := by
    rw [five_map,Finset.card_image_of_injective _ hi,hc]
  have hn : 0 ∉ (r.map f).keys := by
    rw [five_map]
    intro h
    obtain ⟨x,hx,he⟩ := Finset.mem_image.mp h
    have hx' : x = 0 := hi (he.trans (by simp [f]))
    exact hz (hx' ▸ hx)
  have hh := off_axis (r.map f) hm hn h₁ h₂
  rw [five_map] at hh
  rw [← hh]
  ext x
  constructor
  · intro hx
    refine Finset.mem_image.mpr ⟨f x,Finset.mem_compl.mpr ?_,?_⟩
    · intro hg
      obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hg
      exact Finset.mem_compl.mp hx ((hi he) ▸ hy)
    · change s*(s⁻¹*x) = x
      rw [← mul_assoc,mul_inv_cancel₀ (show s ≠ 0 from hs),one_mul]
  · intro hx
    obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hx
    apply Finset.mem_compl.mpr
    intro h
    apply Finset.mem_compl.mp hy
    refine Finset.mem_image.mpr ⟨x,h,?_⟩
    rw [← he]
    change s⁻¹*(s*y) = y
    rw [← mul_assoc,inv_mul_cancel₀ (show s ≠ 0 from hs),one_mul]

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
