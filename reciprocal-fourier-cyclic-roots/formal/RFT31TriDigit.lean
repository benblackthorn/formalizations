module

public import RFT31RigidPalette
public import RFT31RigidFourier

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.TripleTrace

open RigidTrace

variable {ξ ω : ℂ} {w : Word}

theorem digit_sum (hξ : IsPrimitiveRoot ξ 9) (d : Phase) :
    ξ ^ d.val + (ξ ^ 4) ^ d.val + (ξ ^ 7) ^ d.val =
    (if d = 0 then (3 : ℂ) else 0) + (if d = 3 then 3 * ξ ^ 3 else 0) +
    (if d = 6 then 3 * ξ ^ 6 else 0) := by
  by_cases h0 : d = 0
  · subst d
    norm_num [show (0 : Phase) ≠ 3 by decide, show (0 : Phase) ≠ 6 by decide]
  rw [ite_eq_right h0, zero_add]
  by_cases h3 : d = 3
  · subst d
    rw [ite_eq_left rfl, ite_eq_right (by decide : (3 : Phase) ≠ 6),
      show (3 : Phase).val = 3 from rfl, ← pow_mul, ← pow_mul,
      ← periodic_power hξ.pow_eq_one (4 * 3), ← periodic_power hξ.pow_eq_one (7 * 3)]
    change ξ ^ 3 + ξ ^ 3 + ξ ^ 3 = 3 * ξ ^ 3 + 0
    ring
  rw [ite_eq_right h3, zero_add]
  by_cases h6 : d = 6
  · subst d
    rw [ite_eq_left rfl, show (6 : Phase).val = 6 from rfl, ← pow_mul, ← pow_mul,
      ← periodic_power hξ.pow_eq_one (4 * 6), ← periodic_power hξ.pow_eq_one (7 * 6)]
    change ξ ^ 6 + ξ ^ 6 + ξ ^ 6 = 3 * ξ ^ 6
    ring
  rw [ite_eq_right h6, exchange ξ 4 d.val, exchange ξ 7 d.val]
  have all : ∀ a : Fin 9, (a.val : Phase) ≠ 0 → (a.val : Phase) ≠ 3 →
      (a.val : Phase) ≠ 6 → a.val.Coprime 9 := by decide
  have hu : d.val.Coprime 9 := by
    apply all ⟨d.val, d.val_lt⟩ <;> simp [h0, h3, h6]
  calc
    _ = ξ ^ d.val * (1 + (ξ ^ d.val) ^ 3 + (ξ ^ d.val) ^ 6) := by ring
    _ = _ := by rw [third (hξ.pow_of_coprime _ hu), mul_zero]

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.TripleTrace
