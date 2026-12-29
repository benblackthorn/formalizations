module

public import BHP8AxisReceive
public import Mathlib.LinearAlgebra.Matrix.Trace

public section

/- Literal finite-component trace, before any compact-group argument. -/
namespace Butson.EightMoment.Rotation

variable {K L M R W J R₂ W₂ J₂ : Mat Cell}

theorem finite_trace (d : Input K L M R W J R₂ W₂ J₂) (Z : Mat Cell) (k : Fin 4)
    (h : Z*M = U^k.val*M) : (Z*M).trace = if k=0 then 18 else 10 := by
  rw [h]
  have four : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
  rcases four with rfl | rfl | rfl | rfl
  · rw [ite_eq_left rfl]
    change (U^0*M).trace = 18
    rw [pow_zero,one_mul,d.part.fin.tr]; norm_num
  · rw [ite_eq_right (by decide : (1 : Fin 4) ≠ 0)]
    change (U^1*M).trace = 10
    rw [pow_one,d.tr1]
  · rw [ite_eq_right (by decide : (2 : Fin 4) ≠ 0)]
    exact d.tr2
  · rw [ite_eq_right (by decide : (3 : Fin 4) ≠ 0)]
    exact d.tr3

end Butson.EightMoment.Rotation
