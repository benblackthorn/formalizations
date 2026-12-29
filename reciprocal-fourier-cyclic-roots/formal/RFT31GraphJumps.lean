module

public import RFT31GraphWeights
public import RFT31GraphOuter

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus

variable {n : ℕ} [NeZero n] {ω : ℂ}

variable {x : ZMod n → ℂ} {b : ZMod n → ℤ}

/-- Input multiplied pointwise by one character. -/
noncomputable abbrev coloured (ω : ℂ) (x : ZMod n → ℂ) (k j : ZMod n) : ℂ :=
  character ω k j * x j

theorem jumps (hω : IsPrimitiveRoot ω n) (hx : torsion x) (hb : vanishing x b)
    (k : ZMod n) (r : ℤ) (hr : r ≠ 0) :
    (∑ t ∈ levels b, band b (coloured ω x k) (t + r) *
      (starRingEnd ℂ) (band b (coloured ω x k) t)) = 0 := by
  rw [band_jump]
  calc
    _ = ∑ j, ∑ h, character ω k h *
        (if b (j + h) - b j = r then x (j + h) / x j else 0) := by
      refine Finset.sum_congr rfl ?_
      intro j _
      symm
      refine Fintype.sum_equiv (Equiv.addLeft j) _ _ ?_
      intro h
      change _ = if b (j + h) - b j = r then
        coloured ω x k (j + h) * (starRingEnd ℂ) (coloured ω x k j) else 0
      unfold coloured
      by_cases he : b (j + h) - b j = r
      · rw [ite_eq_left he, ite_eq_left he, transform_products hω, torsion_star (hx j),
          div_eq_mul_inv]
      · rw [ite_eq_right he, ite_eq_right he, mul_zero]
    _ = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero ?_
      intro h _
      rw [← Finset.mul_sum, hb h r hr, mul_zero]

theorem one_level (hω : IsPrimitiveRoot ω n) (hx : torsion x) (hb : vanishing x b)
    (k : ZMod n) {a c : ℤ} (ha : band b (coloured ω x k) a ≠ 0)
    (hc : band b (coloured ω x k) c ≠ 0) : a = c :=
  unique_active (fun _ h => levels_mem h) (jumps hω hx hb k) ha hc

end Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus
