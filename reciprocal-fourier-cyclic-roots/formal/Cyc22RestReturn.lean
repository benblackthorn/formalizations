module

public import Cyc22RestCenteredRows

/-! Undo the common row motion and read the original even and odd sets. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Seed

attribute [local instance] primeFact

theorem undo_row {S T : Keys} {c l d : F} (hl : l ≠ 0)
    (he : copy c l S = copy 0 d T) : S = copy (-c/l) (d/l) T := by
  have h (z : F) : c+l*((-c/l)+(d/l)*z) = 0+d*z := by
    have hc : (-c/l)*l = -c := div_mul_cancel₀ _ hl
    have hd : (d/l)*l = d := div_mul_cancel₀ _ hl
    calc
      _ = c+(-c/l)*l + ((d/l)*l)*z := by ring
      _ = _ := by rw [hc,hd]; ring
  ext x
  rw [← copy_mem c hl x, he]
  constructor
  · intro hx
    obtain ⟨z,hz,hx'⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨z,hz,affine_inj c hl ((h z).trans hx')⟩
  · intro hx
    obtain ⟨z,hz,hx'⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨z,hz,(h z).symm.trans (congrArg (fun t => c+l*t) hx')⟩

theorem even_return {a b : F} (h : ({a,b} : Keys) = doubled) :
    bright a b = plus := by
  have he : bright a b = pole ∪ ({a,b} : Keys) := by
    ext z
    simp only [bright,Finset.mem_insert,Finset.mem_union,Finset.mem_singleton]
    simp only [or_assoc,or_comm]
  rw [he,h]; rfl

theorem odd_return {a b : F} (h : ({a,b} : Keys) = doubled) (k l : F) :
    copy k l (shadow a b) = copy k (-l) plus := by
  have he : shadow a b = anti ∪ ({a,b} : Keys) := by
    ext z
    simp only [shadow,Finset.mem_insert,Finset.mem_union,Finset.mem_singleton]
    simp only [or_assoc,or_comm]
  have hd : copy k l doubled = copy k (-l) doubled := by
    ext z
    simp [copy,doubled,neg_mul,mul_neg,or_comm]
  have hu (r : F) (S : Keys) : copy k r (S ∪ doubled) = copy k r S ∪ copy k r doubled :=
    by unfold copy; rw [Finset.image_union]
  rw [he,h,plus,hu,hu,neg_label,hd]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top
