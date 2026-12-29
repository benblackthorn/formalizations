module

public import BHSeedLeading

public section
noncomputable section

namespace BHRamification.Eighth

open BHPrintedPair.P8 (positive)
open scoped ComplexConjugate

private theorem quadraticAt {z : Quad} {W : ℂ} {a b c k : Dig}
    (ha : c3 z = val a) (hb : 1 + s z * conj (s z) = val b)
    (hc : c6 z = val c) (hk : W = val k)
    (nb : 1 + s z * conj (s z) ≠ 0) (nc : c6 z ≠ 0)
    (t : -a = times (times (2,0,0,0) k) (times b c))
    (p : bar c = times (times k k) c) :
    U z = 2 * W ∧ V z = W ^ 2 := by
  constructor
  · rw [U, div_eq_iff (mul_ne_zero nb nc), ha, hb, hc, hk]
    have e := congrArg val t
    norm_num only [val_neg, val_times, val_int, Int.cast_ofNat] at e
    exact e
  · rw [V, div_eq_iff nc, hc, hk, pow_two]
    simpa only [val_bar, val_times] using congrArg val p

theorem products : (U z0 = 2 * w0 ∧ V z0 = w0 ^ 2) ∧
    (U (tr z0) = 2 * -w0 ∧ V (tr z0) = (-w0) ^ 2) := by
  have p := c3H.1
  have q := normalH.1
  have r := c6H.1
  simp only [move_zero] at p q r
  exact ⟨quadraticAt p q r (k := (0,-1,0,0)) (by simp [w0, val])
    normal_nonzero.1 leading_guards.2.2.1 (by decide +kernel) (by decide +kernel),
    quadraticAt (z := tr z0) c3V.1 normalV.1 c6V.1 (k := (0,1,0,0)) (by simp [w0, val])
      normal_nonzero.2 leading_guards.2.2.2 (by decide +kernel) (by decide +kernel)⟩

theorem seedQuadratic :
    U z0 = -((Real.sqrt 2 : ℂ) * (1 + Complex.I)) ∧ U (tr z0) = -U z0 ∧
    V z0 = Complex.I ∧ V (tr z0) = Complex.I := by
  rw [products.1.1, products.2.1, products.1.2, products.2.2, root_sum]
  simp [w0, square]


end BHRamification.Eighth
end
