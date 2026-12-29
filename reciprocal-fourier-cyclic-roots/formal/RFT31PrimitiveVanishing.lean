module

public import RFT31PrimitiveSplit
public import RFT31PrimitiveCongruence

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Ternary

open CongruenceTorus CongruenceTorus.Indexed ThreePower ThreePower.Amplitude
open scoped Classical

variable {n : ℕ} [NeZero n] {K : Subfield ℂ} {ω : ℂ} {B : ZMod n → ℂ}
variable {A x v : ZMod n → ℂ}

variable {R : Finset (ZMod n)} {k : ZMod n}

/-- One absent odd frequency forces a zero sum on the representatives,
with their original character twists. -/
theorem odd_zero (hω : IsPrimitiveRoot ω n) (hn : n = n/2*2)
    (hR : selectors R) (hv : alternatingHalf v) (hk : k.val % 2 = 1)
    (hz : transform ω v k = 0) :
    (∑ i ∈ R.filter (fun j => v j ≠ 0), character ω k i * v i) = 0 := by
  have he : transform ω v k =
      2 * ∑ i ∈ R.filter (fun j => v j ≠ 0), character ω k i * v i := by
    rw [transform,paired_sum hR hn,Finset.sum_filter,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [character_add hω,midpoint_char hω hn,hk,pow_one,hv i]
    by_cases h : v i = 0
    · simp [h]
    rw [ite_eq_left h]
    ring
  exact (mul_eq_zero.mp (he.symm.trans hz)).resolve_left (by norm_num)

theorem collapsed_cube {i j l : ZMod n} (hω : IsPrimitiveRoot ω n)
    (hn : n = n/2*2) (hR : selectors R) (hv : alternatingHalf v)
    (hi : IsOfFinOrder (v i)) (hj : IsOfFinOrder (v j)) (hl : IsOfFinOrder (v l))
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (ht : R.filter (fun a => v a ≠ 0) = {i,j,l})
    (hk : k.val % 2 = 1) (hz : transform ω v k = 0) :
    (character ω k i * v i)^3 = (character ω k j * v j)^3 ∧
      (character ω k i * v i)^3 = (character ω k l * v l)^3 := by
  have h := odd_zero hω hn hR hv hk hz
  rw [ht, Finset.sum_insert (by simp [hij,hil]), Finset.sum_insert (by simp [hjl]),
    Finset.sum_singleton, ← add_assoc] at h
  have ha := twist_unit hω k i (v := v) hi
  have hb := twist_unit hω k j (v := v) hj
  have hc := twist_unit hω k l (v := v) hl
  exact ⟨same_cube ha hb hc h, same_cube ha hc hb (by rw [add_right_comm]; exact h)⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.Ternary
