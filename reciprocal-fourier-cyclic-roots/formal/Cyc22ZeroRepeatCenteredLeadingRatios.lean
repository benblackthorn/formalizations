module

public import Cyc22ZeroRepeatExpCenterPhase
public import Cyc22FiveNodeOneReplacementRatios

import Mathlib.Data.Fin.VecNotation

public section

set_option autoImplicit false

namespace RF.CyclicRootRoles.At22.ZeroRepeat

open Matrix
open scoped BigOperators

/-- Centered five-slot elementary coefficients in the original order. These
expressions depend only on the physical five keys, not a new chosen set. -/
@[expose] def centeredE2 (x : Fin 5 → F) : F :=
  x 0*x 1+x 0*x 2+x 0*x 3+x 0*x 4+x 1*x 2+x 1*x 3+x 1*x 4+x 2*x 3+x 2*x 4+x 3*x 4

/-- Third elementary symmetric sum of five centered row entries. -/
@[expose] def centeredE3 (x : Fin 5 → F) : F :=
  x 0*x 1*x 2+x 0*x 1*x 3+x 0*x 1*x 4+x 0*x 2*x 3+x 0*x 2*x 4+
  x 0*x 3*x 4+x 1*x 2*x 3+x 1*x 2*x 4+x 1*x 3*x 4+x 2*x 3*x 4

/-- Fourth elementary symmetric sum of five centered row entries. -/
def centeredE4 (x : Fin 5 → F) : F :=
  x 0*x 1*x 2*x 3+x 0*x 1*x 2*x 4+x 0*x 1*x 3*x 4+x 0*x 2*x 3*x 4+x 1*x 2*x 3*x 4

/-- Product of the five centered row entries. -/
def centeredE5 (x : Fin 5 → F) : F := x 0*x 1*x 2*x 3*x 4

theorem center_monic_at (x : Fin 5 → F) (h : ∑ j, x j = 0) (i : Fin 5) :
    (x i)^5+centeredE2 x*(x i)^3-centeredE3 x*(x i)^2+
      centeredE4 x*x i-centeredE5 x = 0 := by
  have side : x 0+x 1+x 2+x 3+x 4 = 0 := by
    simpa only [Fin.sum_univ_five] using h
  have factored :
      (x i-x 0)*(x i-x 1)*(x i-x 2)*(x i-x 3)*(x i-x 4) =
      (x i)^5-(x 0+x 1+x 2+x 3+x 4)*(x i)^4+
      centeredE2 x*(x i)^3-centeredE3 x*(x i)^2+centeredE4 x*x i-centeredE5 x := by
    unfold centeredE2 centeredE3 centeredE4 centeredE5
    ring
  rw [side,zero_mul,sub_zero] at factored
  rw [← factored]
  fin_cases i <;> simp

/-- The tuple weight uses precisely the five chosen inverse factorials.
The three possible degrees 10,11,12 use only four ordered tuples. -/
@[expose] noncomputable def centeredTupleValue (z L : Fin 5 → F) (k : Fin 5 → ℕ) : F :=
  (mono5 z k).det * (mono5 L k).det * ∏ j, ((k j).factorial : F)⁻¹

/-- Product of the two Vandermonde determinants and reciprocal factorials. -/
@[expose] noncomputable def centeredLeading (z L : Fin 5 → F) : F :=
  (vand5 z).det * (vand5 L).det * ∏ j : Fin 5, ((j.val).factorial : F)⁻¹

theorem centeredTuple_degree10 (z L : Fin 5 → F) :
    centeredTupleValue z L ![0,1,2,3,4] = centeredLeading z L := by
  have e : (![0,1,2,3,4] : Fin 5 → ℕ) = Fin.val := by
    funext i
    fin_cases i <;> rfl
  rw [e]; rfl

theorem centeredTuple_degree11 (z L : Fin 5 → F) (hz : ∑ j, z j = 0) :
    centeredTupleValue z L ![0,1,2,3,5] = 0 := by
  rw [centeredTupleValue, ratio01235 z (centeredE2 z) (centeredE3 z) (centeredE4 z)
    (centeredE5 z) (center_monic_at z hz)]
  simp

theorem centeredTuple_degree12 (z L : Fin 5 → F)
    (hz : ∑ j, z j = 0) (hL : ∑ j, L j = 0) :
    centeredTupleValue z L ![0,1,2,3,6] + centeredTupleValue z L ![0,1,2,4,5] =
      centeredLeading z L * centeredE2 z * centeredE2 L := by
  let hz' := center_monic_at z hz
  let hL' := center_monic_at L hL
  have hWeights :
      (∏ j : Fin 5, ((![0,1,2,3,6] j).factorial : F)⁻¹) +
      (∏ j : Fin 5, ((![0,1,2,4,5] j).factorial : F)⁻¹) =
      ∏ j : Fin 5, ((j.val).factorial : F)⁻¹ := by decide +kernel
  unfold centeredTupleValue centeredLeading
  rw [ratio01236 z _ _ _ _ hz', ratio01236 L _ _ _ _ hL',
    ratio01245 z _ _ _ _ hz', ratio01245 L _ _ _ _ hL', ← hWeights]
  ring

end RF.CyclicRootRoles.At22.ZeroRepeat
