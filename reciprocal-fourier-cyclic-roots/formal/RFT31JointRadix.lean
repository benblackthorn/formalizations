module

public import RFT31JointEncoder

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.JointNine

open RigidTrace

/-- Base-64 evaluation of the nine coefficients by nested multiplication. -/
abbrev horner (v : Phase → ℤ) : ℤ :=
  v 0 + 64 * (v 1 + 64 * (v 2 + 64 * (v 3 + 64 * (v 4 +
    64 * (v 5 + 64 * (v 6 + 64 * (v 7 + 64 * v 8)))))))

/-- Evaluation after reducing the last three powers by the ninth cyclotomic relation. -/
abbrev remSix (v : Phase → ℤ) : ℤ :=
  v 0 - v 6 + 64 * (v 1 - v 7 + 64 * (v 2 - v 8 +
    64 * (v 3 - v 6 + 64 * (v 4 - v 7 + 64 * (v 5 - v 8)))))

theorem digit_order (f : Phase → ℤ) :
    ∑ d : Phase, f d = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  have he : accumulate (fun i => f i) 9 = ∑ d : Phase, f d := by
    rw [accumulate_eq, Finset.sum_range]
    refine Fintype.sum_equiv (ZMod.finEquiv 9).toEquiv _ _ ?_
    intro i
    exact congrArg f (ZMod.natCast_zmod_val ((ZMod.finEquiv 9) i))
  rw [← he]
  change 0 + f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 = _
  rw [zero_add]

theorem expand (v : Phase → ℤ) :
    ∑ d : Phase, v d * (64 : ℤ) ^ d.val = horner v := by
  rw [digit_order]
  change v 0 * 64 ^ 0 + v 1 * 64 ^ 1 + v 2 * 64 ^ 2 + v 3 * 64 ^ 3 +
    v 4 * 64 ^ 4 + v 5 * 64 ^ 5 + v 6 * 64 ^ 6 + v 7 * 64 ^ 7 + v 8 * 64 ^ 8 = _
  unfold horner
  ring

/-- Monic division by 1+X³+X⁶ at X=64, retaining all six signed digits. -/
theorem monic (v : Phase → ℤ) :
    horner v = remSix v + modulus64 * (v 6 + 64 * (v 7 + 64 * v 8)) := by
  unfold horner remSix modulus64
  ring

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.JointNine
