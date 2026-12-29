module

public import RFT31LastFilter

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry

variable {ι : Type} {s : Finset ι} {x : ι → ℕ} {q : ℤ} {ξ : ℂ}

theorem each_frequency (hξ : IsPrimitiveRoot ξ conductor)
    (he : (∑ i ∈ s, ξ ^ x i) = (q : ℂ)) (a k : ℕ) :
    (∑ i ∈ s, factor (ξ^k) steps * (ξ^k)^(x i+a)) =
      (q : ℂ) * (factor (ξ^k) steps * (ξ^k)^a) := by
  by_cases h : factor (ξ^k) steps = 0
  · simp [h]
  rw [← Finset.mul_sum]
  simp only [pow_add, ← Finset.sum_mul, conjugate_eq hξ he k (supported hξ h)]
  ring

/-- The integer equation is recovered *before* passing to a residue ring. -/
theorem integer_relation (hξ : IsPrimitiveRoot ξ conductor)
    (he : (∑ i ∈ s, ξ ^ x i) = (q : ℂ)) (a : ℕ) :
    (∑ i ∈ s, diff atom steps (x i+a)) = q * diff atom steps a := by
  have hh := Finset.sum_congr (rfl : Finset.range conductor = Finset.range conductor)
    (fun k _ => each_frequency hξ he a k)
  rw [Finset.sum_comm, ← Finset.mul_sum, weighted hξ steps a] at hh
  simp only [weighted hξ steps, ← Finset.mul_sum] at hh
  rw [mul_left_comm (q : ℂ)] at hh
  have hn : (conductor : ℂ) ≠ 0 := by norm_num [conductor]
  have h := mul_left_cancel₀ hn hh
  exact_mod_cast h

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry
