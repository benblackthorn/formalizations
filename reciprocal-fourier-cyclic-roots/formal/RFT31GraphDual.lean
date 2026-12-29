module

public import RFT31GraphFourier

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus

variable {n : ℕ} [NeZero n] {ω : ℂ}

theorem dual (hω : IsPrimitiveRoot ω n) (x : ZMod n → ℂ) (h : ZMod n) :
    (∑ k, character ω k (-h) * transform ω x k) = (n : ℂ) * x h := by
  calc
    _ = ∑ j, (∑ k, character ω k (j + -h)) * x j := by
      simp only [transform, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro k _
      rw [← mul_assoc, mul_comm (character ω k (-h)), ← character_add hω]
    _ = _ := by simp [character_total hω, ite_mul, ← sub_eq_add_neg, sub_eq_zero]

theorem nonzero_transform (hω : IsPrimitiveRoot ω n) {x : ZMod n → ℂ}
    {j : ZMod n} (hj : x j ≠ 0) : ∃ k, transform ω x k ≠ 0 := by
  by_contra hbad
  have hv (k : ZMod n) : transform ω x k = 0 := by
    by_contra he
    exact hbad ⟨k, he⟩
  have h := dual hω x j
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  exact mul_ne_zero hn hj (by simpa only [hv, mul_zero, Finset.sum_const_zero] using h.symm)

theorem transform_injective (hω : IsPrimitiveRoot ω n) :
    Function.Injective (transform (n := n) ω) := by
  intro x y he
  funext j
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n) : (n : ℂ) ≠ 0)
  rw [← dual hω x j, he, dual hω y j]

/-- This division takes place over the characteristic-zero field, never modulo q. -/
theorem in_field (hω : IsPrimitiveRoot ω n) {K : Subfield ℂ} (hk : ω ∈ K)
    {x : ZMod n → ℂ} (hx : ∀ k, transform ω x k ∈ K) (j : ZMod n) : x j ∈ K := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have ht : (n : ℂ) * x j ∈ K := by
    rw [← dual hω]
    exact K.sum_mem fun k _ => K.mul_mem (K.pow_mem (K.pow_mem hk _) _) (hx k)
  have hq := K.div_mem ht (natCast_mem K n)
  have he : (n : ℂ) * x j / n = x j := (div_eq_iff hn).mpr (mul_comm _ _)
  rwa [he] at hq

end Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus
