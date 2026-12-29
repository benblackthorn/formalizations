module

public import Cyc22PaleyFourKernel

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

theorem four_patch_three (l x u v a b : F) :
    fourPatch (fun t => t^3) l x u v a b =
      6 * fourV a b * x * (v-u) * (u+v-x) := by
  simp only [fourPatch,four_at_three]
  unfold fourV
  ring

theorem four_patch_four {x u v : F} (hx : x = u+v) (l a b : F) :
    fourPatch (fun t => t^4) l x u v a b =
      8 * fourV a b * x * fourV u v * (3*l-(a+b)) := by
  simp only [fourPatch,four_at_four,hx]
  unfold fourV
  ring

private theorem reduced_kernel (l d u v : F) :
    (v-u) * (fourK (l*(u+v)) (3*l) d (u+v) (u*v) - fourK 0 (3*l) d (u+v) (u*v)) -
      (u+v) * (fourK (l*u) (3*l) d (u+v+v) ((u+v)*v) +
        fourK 0 (3*l) d (u+v+v) ((u+v)*v)) +
      (u+v) * (fourK (l*v) (3*l) d (u+v+u) ((u+v)*u) +
        fourK 0 (3*l) d (u+v+u) ((u+v)*u)) =
      -24*(u+v)*(v-u)*(u^2+v^2)*l*(d-2*l^2) := by
  unfold fourK
  ring

theorem four_patch_six {x u v l a b : F} (hx : x = u+v) (hm : a+b = 3*l) :
    fourPatch (fun t => t^6) l x u v a b =
      -24 * fourV a b * x * fourV u v * (u^2+v^2) * (l*((a-l)*(b-l))) := by
  have hd : (a-l)*(b-l) = a*b-2*l^2 := by linear_combination -l * hm
  have hu : fourV x u = -x*u*v := by rw [hx,fourV]; ring
  have hv : fourV x v = -x*u*v := by rw [hx,fourV]; ring
  simp only [fourPatch,four_at_six,hu,hv,hm,hd]
  rw [hx,show fourV u v = u*v*(v-u) from rfl]
  linear_combination (fourV a b * u * v) * reduced_kernel l (a*b) u v

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
