module

public import Cyc22PaleySixFieldTriple
public import Cyc22PaleySixFieldShift

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SixField

variable {q : C22ProjectiveRoot} {A B : Signal} {k l : F} {C D : Keys}

theorem coefficients_plus (g : ChannelsAt q (X k l) (Y k l) C D A B) (hl : l ≠ 0)
    (h : F) {v : F} (hv : v ∈ C) :
    (coefficients q A B k l h).value (capWave q ((v-h)*l)) = 0 := by
  have he : probe q A h k v + probe q B h k v = 0 := by
    rw [probe,probe,← add_mul,← Pi.add_apply,← ft_add,g.plus v hv,zero_mul]
  rw [triple_even hl g.left,triple_odd hl g.right] at he
  simp only [Lacuna.value,coefficients]
  linear_combination he

theorem coefficients_sign (g : ChannelsAt q (X k l) (Y k l) C D A B) (hl : l ≠ 0)
    {h : F} (hh : h ∈ D) :
    (coefficients q A B k l h).sign = 0 := by
  have he : probe q A h k h - probe q B h k h = 0 := by
    rw [probe,probe,← sub_mul,← Pi.sub_apply,← ft_sub,g.minus h hh,zero_mul]
  rw [triple_even hl g.left,triple_odd hl g.right] at he
  simp only [sub_self,zero_mul,capWave_zero,one_pow,mul_one] at he
  simp only [Lacuna.sign,coefficients]
  linear_combination he

theorem coefficients_clear (g : ChannelsAt q (X k l) (Y k l) C D A B)
    (hl : l ≠ 0) (h : F) (r : Five) (z d s : F)
    (he : C = r.keys.image (fun x => z+x*d)) (hh : h = z+s*d) :
    (coefficients q A B k l h).clears q (r.shift (l*d) s).keys := by
  intro u hu
  rw [Five.shift,five_map] at hu
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
  have hy : z+x*d ∈ C := by
    rw [he]
    exact Finset.mem_image.mpr ⟨x,hx,rfl⟩
  rw [show l*d*(x-s) = (z+x*d-h)*l by rw [hh]; ring]
  exact coefficients_plus g hl h hy

end SixField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
