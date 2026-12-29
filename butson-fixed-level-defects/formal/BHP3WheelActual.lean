module

public import BHP3WheelLocal
public import BHP3DiagonalLocal

public section

/- Source exponent u and doubled exponent 2u at ONE fixed XY
representative. Turning that representative k times relates the pair
u=3^k, 2u to the original target exponents 1,2. This theorem itself
makes no assertion about cross-character intertwiners. -/
namespace BHP3Rect.Wheel
open Gauss Spectrum BHP3Minor.Lift

variable {K : Type*} [Field K] {χ : Phase K} {b : K} {u v : F}

theorem nontrivial_at (hn : χ.val 1 ≠ 1) (hu : u*v = 1) : χ.val v ≠ 1 := by
  intro he
  have hm (n : ℕ) : χ.val (n • v) = 1 := by
    induction n with
    | zero => rw [zero_smul,χ.zero]
    | succ n ih => rw [succ_nsmul,χ.add,ih,he,one_mul]
  have hcast : ∀ a : F, (a.val : F) = a := by decide
  have h := hm u.val
  rw [nsmul_eq_mul, hcast u, hu] at h
  exact hn h

end BHP3Rect.Wheel
