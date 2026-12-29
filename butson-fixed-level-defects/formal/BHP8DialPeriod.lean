module

public import BHP8SixMoment
public import BHC5ClockPower

public section

/- The physical Fourier dial is periodic by the literal shift of its
   partially transformed entries. No choice of eigenbasis or of a
   logarithm for the clock is involved. -/
noncomputable section
namespace Butson.EightMoment.PeakBridge

open Butson.SheetMeasure.Partial
  (T shift moved synth analyze packed raw_one synth_analyze clock_act)

variable {q : ℕ} [NeZero q]

omit [NeZero q] in
private theorem shift_zero (w : ZMod q → ZMod q → ℂ) : shift 0 w = w := by
  funext a m
  simp [shift]

theorem dial_period (q : ℕ) [NeZero q] : T q (root q) ^ q = 1 := by
  have hz := primitive q
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
  have fixed (v : (ZMod q × ZMod q) → ℂ) :
      (T q (root q) ^ q).mulVec v = v := by
    let f : ZMod q → ZMod q → ℂ := fun i j => v (i,j)
    have p : packed f = v := by funext x; cases x; rfl
    have a := clock_act hz hq q (analyze (root q) f)
    rw [ZMod.natCast_self, shift_zero, synth_analyze hz hq, p] at a
    exact a
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [fixed, Matrix.one_mulVec]

theorem dial_reduce (q : ℕ) [NeZero q] (m : ℕ) :
    T q (root q) ^ (m % q) = T q (root q) ^ m := by
  calc
    _ = T q (root q) ^ (m % q) * (T q (root q) ^ q) ^ (m / q) := by
      rw [dial_period, one_pow, mul_one]
    _ = _ := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]

end Butson.EightMoment.PeakBridge
end
