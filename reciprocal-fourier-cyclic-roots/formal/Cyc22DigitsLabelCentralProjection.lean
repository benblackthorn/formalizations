module

public import Cyc22DigitsLabelCentralResidual
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.C2pNewton
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Digits.Center

open C22Incidence
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {X C D : Keys} {A B : Signal}
variable {h y z : F} {b c : ℂ}

private theorem shifted (q : C22ProjectiveRoot) (x y h : F) :
    (∑ r : F, sign (r-h) * capWave q ((r-h)*y) * capWave q ((h-r)*x)) =
      tone x y * gauss q := by
  let e : F ≃ F := ⟨fun r => r-h,fun r => r+h,fun _ => sub_add_cancel _ _,
    fun _ => add_sub_cancel_right _ _⟩
  rw [tone,← gauss_eval q (y-x),
    ← Equiv.sum_comp e (fun r => sign r * capWave q (r*(y-x)))]
  refine Finset.sum_congr rfl fun r _ => ?_
  change _ = sign (r-h) * capWave q ((r-h)*(y-x))
  rw [mul_assoc,← capWave_add,show (r-h)*y+(h-r)*x = (r-h)*(y-x) by ring]

/-- Both coefficients and the signs are read in the same centred
frame. The omitted frequency is −x; no spectral axis is dropped. -/
theorem project_gap (w : TwoTerms q X C D h y z A B b c)
    (a : F) {x : F} (hx : x ∉ X) :
    (∑ r : F, gap q a h A B r * capWave q ((h-r)*x)) =
      -(scale q a * (tone x y * b + tone x z * c)) := by
  have ho : (∑ r : F, ft q A r * capWave q ((h-r)*x)) = 0 :=
    probe_zero q w.channels.left h hx
  have he (r : F) : gap q a h A B r * capWave q ((h-r)*x) =
      ft q A r * capWave q ((h-r)*x) -
      sign a * sign (r-h) * ft q B r * capWave q ((h-r)*x) := by rw [gap,sub_mul]
  simp only [he,Finset.sum_sub_distrib,ho,zero_sub]
  apply congrArg Neg.neg
  calc
    _ = ∑ r : F,
        (sign (r-h)*capWave q ((r-h)*y)*capWave q ((h-r)*x)*(sign a*b) +
        sign (r-h)*capWave q ((r-h)*z)*capWave q ((h-r)*x)*(sign a*c)) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [w.wave]
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,
        shifted q x y h,shifted q x z h,scale]
      ring

end C22Digits.Center

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
