module

public import RFT31OrbitSumStatement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.T39Orbit

open BoundaryFibre NinthRoster NinthRoster.CyclicFibre T39Parity

variable {ω : ℂ} {x w P : Time → ℂ} {T : Finset Time} {n : ℕ} {z a : R}

theorem exponentClass : ∀ a : R, power a % 3 = 1 := by decide

theorem exponentUnit : ∀ a : R, a ≠ 0 → (power a).Coprime 78 := by decide

theorem powerSlot : ∀ a : R, (power a : Time) = slot true a := by decide
theorem baseMul : ∀ a b : R, base a * base b = base (a*b) := by decide
theorem cross : ∀ a : R, base a * (13 : Time) = 0 := by decide

theorem slotBase (b : Bool) (s t : R) :
    slot b s * base t = base (s*t) := by
  cases b
  · exact baseMul _ _
  · change (base s + 13)*base t = _
    rw [add_mul,baseMul,mul_comm (13 : Time),cross,add_zero]

theorem turnMult (a : R) (k : Time) : turn a k = (power a : Time) * k := by
  have he (s : R) (b : Bool) : slot true a * slot b s = slot b (a*s) := by
    cases b
    · exact slotBase true _ _
    · change (base a+13)*(base s+13) = base (a*s)+13
      rw [mul_add,add_mul,baseMul,mul_comm (13 : Time) (base s),cross,add_zero,
        add_mul,cross,zero_add,show (13 : Time)*13 = 13 by decide]
  rw [powerSlot]
  exact (he (res k) (parity k)).symm.trans
    (congrArg (fun t => slot true a * t) (pack k))

theorem turnZero (k : Time) : turn 0 k = anchor (parity k) := by
  rw [turn,zero_mul,slotZero]

theorem turnParity (a : R) (k : Time) : parity (turn a k) = parity k :=
  (T39Parity.unpack _ _).2

end Legendre.Kary.Signed.Laurent.FourierNewton.T39Orbit
