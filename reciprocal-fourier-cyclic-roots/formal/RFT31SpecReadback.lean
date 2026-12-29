module

public import RFT31P17Statement
public import RFT31SpecStatement
public import RFT31OrbitRecoding

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.NinthFibre

open RigidTrace CyclicFibre

variable {ξ ω : ℂ}

theorem ninth_digit {z : ℂ} (hz : z ^ 9 = 1) (d : Phase) :
    z ^ d.val = z ^ (if d.val = 8 then (-1 : ℤ) else (d.val : ℤ)) := by
  by_cases hd : d.val = 8
  · rw [ite_eq_left hd, hd, zpow_neg_one]
    have hn : z ≠ 0 := by
      intro he
      rw [he, zero_pow (by decide)] at hz
      exact zero_ne_one hz
    apply mul_right_cancel₀ hn
    rw [← pow_succ, inv_mul_cancel₀ hn]
    exact hz
  · rw [ite_eq_right hd, zpow_natCast]

theorem p17_cube (hξ : IsPrimitiveRoot ξ 9) : IsPrimitiveRoot (ξ ^ 3) 3 :=
  IsPrimitiveRoot.pow (by decide : 0 < 9) hξ rfl

theorem p17_ninth (a : Phase) (hξ : IsPrimitiveRoot ξ 9) :
    (ξ ^ a.val) ^ 9 = 1 := by
  rw [exchange ξ a.val 9, hξ.pow_eq_one, one_pow]

theorem p17_one (a : Phase) (hξ : IsPrimitiveRoot ξ 9) : ‖ξ ^ a.val‖ = 1 := by
  rw [norm_pow, hξ.norm'_eq_one (by decide), one_pow]

theorem p17_initial (a : Phase) (b : Bool) : p17Word a b 0 = 0 := by
  have hc : ternary (shape 16).1 b 0 = 0 := by cases b <;> rfl
  have hd : (shape 16).2 b 0 = 0 := by cases b <;> rfl
  rw [p17Word, hc, hd, mul_zero, add_zero]

theorem p17_read (a : Phase) (b : Bool) (hξ : IsPrimitiveRoot ξ 9) :
    row (p17Word a b) ξ = P17.letter b (ξ ^ 3) (ξ ^ a.val) := by
  funext j
  rw [row, p17_initial, sub_zero]
  change ξ ^ (3 * orderThree (shape 16).1 b j + a * (shape 16).2 b j).val = _
  rw [periodic_add hξ.pow_eq_one, rescale hξ.pow_eq_one, rescale hξ.pow_eq_one,
    ninth_digit (p17_ninth a hξ)]; rfl

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.NinthFibre
