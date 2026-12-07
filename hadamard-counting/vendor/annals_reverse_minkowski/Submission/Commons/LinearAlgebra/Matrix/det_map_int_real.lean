-- Modified from the upstream source for Lean 4.36 module compatibility.

module
-- Modified for Lean 4.36.0 and its Mathlib release by Benedek Blackthorn.

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

namespace Commons.LinearAlgebra.Matrix

theorem det_map_int_real {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ) :
    (A.map (fun z : ℤ => (z : ℝ))).det = ((A.det : ℤ) : ℝ) := by
  exact (Int.cast_det A).symm

end Commons.LinearAlgebra.Matrix
