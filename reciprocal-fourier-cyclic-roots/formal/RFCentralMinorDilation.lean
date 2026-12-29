module

public import RFCentralUniversalFourierFour

public section

namespace RF.Central11.CoefficientSaturation

open scoped BigOperators

noncomputable section

/-- Multiplying a key by a field element moves the same multiplier
onto the Galois-character index. -/
theorem character_scale {q : ℂ} (hq : IsPrimitiveRoot q 11)
    (k m x : ZMod 11) :
    character q k (m*x) = character q (k*m) x := by
  have hp : (q^k.val)^11 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hq.pow_eq_one, one_pow]
  unfold character
  rw [ZMod.val_mul, ZMod.val_mul, periodic hp,
      periodic hq.pow_eq_one, ← pow_mul, ← pow_mul, Nat.mul_assoc]

/-- The actual Fourier minor of dilated keys is the original minor
at the correspondingly dilated Galois character. -/
theorem minor_dilate {q : ℂ} (hq : IsPrimitiveRoot q 11)
    (m n k : ZMod 11) (a b : Fin 4 → ZMod 11) :
    Matrix.det (fun i j : Fin 4 => character q k ((m*a i)*(n*b j))) =
      Matrix.det (fun i j : Fin 4 => character q (k*(m*n)) (a i*b j)) := by
  apply congrArg Matrix.det
  funext i j
  rw [show (m*a i)*(n*b j) = (m*n)*(a i*b j) by ring, character_scale hq]

end
end RF.Central11.CoefficientSaturation
