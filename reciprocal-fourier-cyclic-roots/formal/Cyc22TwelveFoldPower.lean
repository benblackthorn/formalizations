module

public import Cyc22TwelveFoldDet
import Mathlib.FieldTheory.Finite.Basic

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
noncomputable section
open scoped BigOperators

namespace Fold

theorem uncube (x : K) : (x^3)^7 = x := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  by_cases h : x = 0
  · simp [h]
  have hf : x^10 = 1 := ZMod.pow_card_sub_one_eq_one h
  rw [← pow_mul, show 3*7 = 10*2+1 by decide,pow_add,pow_mul,hf,one_pow,one_mul,pow_one]

theorem no_cube_phase {u v : K} (huv : u ≠ v) : u^2 + u*v + v^2 ≠ 0 := by
  intro h
  have hc : u^3 = v^3 := sub_eq_zero.mp (calc
    u^3 - v^3 = (u-v)*(u^2+u*v+v^2) := by ring
    _ = 0 := by rw [h,mul_zero])
  exact huv ((uncube u).symm.trans ((congrArg (·^7) hc).trans (uncube v)))

theorem first_moment (m : K → K) (u v x y z : K) :
    wedge m (fun j => j) u v x y z =
      (u-v)*(m x*(y-z) + m y*(z-x) + m z*(x-y)) := by
  unfold wedge
  ring

theorem third_moment (A B u v x y z : K) :
    wedge (fun i => A*i+B) (fun j => j^3) u v x y z =
      (u-v)*((x-y)*(y-z)*(z-x))*((u^2+u*v+v^2)*A*(x+y+z) - 3*u*v*B) := by
  unfold wedge
  ring

theorem affine {m : K → K} {u v x y z A B : K}
    (huv : u ≠ v) (hxy : x ≠ y) (hx : m x = A*x+B) (hy : m y = A*y+B)
    (he : wedge m (fun j => j) u v x y z = 0) : m z = A*z+B := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  rw [first_moment,hx,hy] at he
  have h := (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr huv)
  apply mul_right_cancel₀ (sub_ne_zero.mpr hxy)
  apply sub_eq_zero.mp
  calc
    _ = (A*x+B)*(y-z) + (A*y+B)*(z-x) + m z*(x-y) := by ring
    _ = 0 := h

theorem slope {m : K → K} {u v x y z A B : K}
    (huv : u ≠ v) (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x)
    (hx : m x = A*x+B) (hy : m y = A*y+B) (hz : m z = A*z+B)
    (he : wedge m (fun j => j^3) u v x y z = 0) :
    (u^2+u*v+v^2)*A*(x+y+z) = 3*u*v*B := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hw : wedge (fun i => A*i+B) (fun j => j^3) u v x y z = 0 := by
    simpa only [wedge,hx,hy,hz] using he
  rw [third_moment] at hw
  exact sub_eq_zero.mp ((mul_eq_zero.mp hw).resolve_left
    (mul_ne_zero (sub_ne_zero.mpr huv)
      (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hxy) (sub_ne_zero.mpr hyz))
        (sub_ne_zero.mpr hzx))))

end Fold

end
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
