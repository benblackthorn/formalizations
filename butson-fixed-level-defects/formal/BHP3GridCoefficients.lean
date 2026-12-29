module

public import BHP3GridPrimary

public section

/- Equality on the first column already reads all three entries
because the ordered Krylov columns have nonzero determinant. -/
namespace BHP3Rect.Paired
open Spectrum BHP3Minor.Lift

theorem form_coeff {A : Raw ℂ} (hp : Wheel.pivot A ≠ 0)
    {c b d e f g : ℂ} (he : Wheel.form A c b d = Wheel.form A e f g) :
    c = e ∧ b = f ∧ d = g := by
  have row (i : Fin 3) :
      c * (1 : Raw ℂ) i 0 + b * A i 0 + d * (A*A) i 0 =
      e * (1 : Raw ℂ) i 0 + f * A i 0 + g * (A*A) i 0 :=
    congrArg (fun M : Raw ℂ => M i 0) he
  have r := row 1
  have s := row 2
  simp only [Matrix.one_apply, ite_eq_right (by decide : (1 : Fin 3) ≠ 0),
    ite_eq_right (by decide : (2 : Fin 3) ≠ 0), mul_zero, zero_add] at r s
  have hb : (b-f) * Wheel.pivot A = 0 := by
    unfold Wheel.pivot
    linear_combination (A*A) 2 0 * r - (A*A) 1 0 * s
  have hd : (d-g) * Wheel.pivot A = 0 := by
    unfold Wheel.pivot
    linear_combination A 1 0 * s - A 2 0 * r
  have bf := sub_eq_zero.mp ((mul_eq_zero.mp hb).resolve_right hp)
  have dg := sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_right hp)
  refine ⟨?_,bf,dg⟩
  have t := row 0
  rw [bf,dg,Matrix.one_apply,ite_eq_left rfl,mul_one,mul_one] at t
  exact add_right_cancel (add_right_cancel t)

variable {χ : Phase ℂ}

theorem turn_guard (hn : χ.val 1 ≠ 1) (k : Fin 4) :
    turnValue χ 1 k ^ 5 = 1 ∧ turnValue χ 1 k ≠ 1 := by
  refine ⟨phase_five χ _,?_⟩
  rw [turnValue,mul_one]
  apply Wheel.nontrivial_at hn (u := (3 : F)^k.val)
  rw [mul_comm,inverse_power]

theorem seed_guard (hn : χ.val 1 ≠ 1) (i : Wave) :
    Wheel.pivot (seedMat χ i) ≠ 0 := by
  have h := turn_guard hn i.1
  exact (Wheel.two_tests h.1 h.2 (kind i.2)).1

end BHP3Rect.Paired
