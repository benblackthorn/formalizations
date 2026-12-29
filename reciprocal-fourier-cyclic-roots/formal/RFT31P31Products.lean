module

public import RFT31P31Rows
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.SixInputs.P31

/-- Keep both t and t⁻¹ until their corresponding cross terms are visible. -/
private theorem expand_pair (r s R S m n M N y t : ℂ) (hy : y ≠ 0) (ht : t ≠ 0) :
    (t⁻¹*r+s)*(t*R+S) + y*(m-t*n)*(y⁻¹*(M-t⁻¹*N)) =
      r*R+s*S+m*M+n*N + t*(s*R-n*M) - t⁻¹*(m*N-r*S) := by
  calc
    _ = (t⁻¹*r+s)*(t*R+S) + (y*y⁻¹)*((m-t*n)*(M-t⁻¹*N)) := by ring
    _ = (t*t⁻¹)*(r*R+n*N)+s*S+m*M + t*(s*R-n*M) - t⁻¹*(m*N-r*S) := by
      rw [mul_inv_cancel₀ hy]
      ring
    _ = _ := by rw [mul_inv_cancel₀ ht]; ring

private theorem mixed {z x : ℂ} (hz : IsPrimitiveRoot z 6) (hx : x^13 = 1) (w W : ℂ) :
    high z x w * low z⁻¹ x⁻¹ W - low z⁻¹ x⁻¹ w * high z x W = 0 := by
  calc
    _ = (w-W)*(oddHigh z x*evenLow z⁻¹ x⁻¹ - evenHigh z x*oddLow z⁻¹ x⁻¹) := by
      unfold high low
      ring
    _ = 0 := by rw [cross hz hx, sub_self, mul_zero]

private theorem polar (a b c d A B C E w : ℂ) (hw : w ≠ 0) :
    2*((a+w*b)*(A+w⁻¹*B) + (c+w*d)*(C+w⁻¹*E) +
      (C+w*E)*(c+w⁻¹*d) + (A+w*B)*(a+w⁻¹*b)) =
    (2+w+w⁻¹)*((a+b)*(A+B)+(c+d)*(C+E)) +
    (2-w-w⁻¹)*((a-b)*(A-B)+(c-d)*(C-E)) := by
  calc
    _ = (2+w+w⁻¹)*((a+b)*(A+B)+(c+d)*(C+E)) +
        (2-w-w⁻¹)*((a-b)*(A-B)+(c-d)*(C-E)) + 4*(w*w⁻¹-1)*(b*B+d*E) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hw]; ring

/-- Form the two same-label powers, including the reciprocal odd weight.
The common factor y of the second bank is retained on both sides of its product. -/
theorem paired {z x w y t : ℂ} (hz : IsPrimitiveRoot z 6) (hx : x^13 = 1)
    (hw : w ≠ 0) (hy : y ≠ 0) (ht : t ≠ 0) :
    (t⁻¹ * low z x w + high z x w) *
      (t * low z⁻¹ x⁻¹ w⁻¹ + high z⁻¹ x⁻¹ w⁻¹) +
    y * (high z⁻¹ x⁻¹ w - t * low z⁻¹ x⁻¹ w) *
      (y⁻¹ * (high z x w⁻¹ - t⁻¹ * low z x w⁻¹)) =
    54 - (2+w+w⁻¹)*P30.total x := by
  have reverse_mixed := mixed hz.inv (x := x⁻¹) (by rw [inv_pow,hx,inv_one]) w w⁻¹
  simp only [inv_inv] at reverse_mixed
  rw [expand_pair _ _ _ _ _ _ _ _ _ _ hy ht]
  simp only [mixed hz hx w w⁻¹, reverse_mixed, mul_zero, add_zero, sub_zero]
  apply mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num)
  have h := polar (evenLow z x) (oddLow z x) (evenHigh z x) (oddHigh z x)
    (evenLow z⁻¹ x⁻¹) (oddLow z⁻¹ x⁻¹) (evenHigh z⁻¹ x⁻¹) (oddHigh z⁻¹ x⁻¹) w hw
  rw [plus hz hx, minus hz hx] at h
  exact h.trans (by ring)

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.SixInputs.P31
