module

public import ConductorDescent.Applications.BlockTransform

/-!
# Recovering the lag sums from the complex spectrum

Multiply the transformed function by the opposite character at
one prescribed time and sum over frequencies.
-/

public section

namespace ConductorDescent

open BinaryOverlap

variable {ω : ℂ}

private theorem recover_lag (hω : IsPrimitiveRoot ω 29) (f : ZMod 29 → ℂ) (s : ZMod 29) :
    (∑ j, (∑ t, f t * χ ω (j * -t)) * χ ω (j * s)) = f s * 29 := by
  have hs (t j : ZMod 29) : f t * χ ω (j * -t) * χ ω (j * s) =
      f t * χ ω (j * (s - t)) := by
    rw [mul_assoc, ← char_add hω, ← mul_add, neg_add_eq_sub]
  simp_rw [Finset.sum_mul, hs]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, orthogonal hω, sub_eq_zero, mul_ite, mul_zero]
  rw [Fintype.sum_ite_eq, Nat.cast_ofNat]

theorem recover_block (hω : IsPrimitiveRoot ω 29) {A : CyclicTime 29 → ℂ}
    {L : ℕ} {u w : ℂ}
    (he : ∀ j, blockValue A L u ω j * star (blockValue A L u ω j) =
      blockValue A L w ω j * star (blockValue A L w ω j)) (t : CyclicTime 29) :
    edgeLag A L (u, u) t = edgeLag A L (w, w) t := by
  have hf (z : ℂ) :
      (∑ j, blockValue A L z ω j * star (blockValue A L z ω j) * χ ω (j * t.toAdd)) =
        edgeLag A L (z, z) t * 29 := by
    simp_rw [← edge_transform hω]
    exact recover_lag hω (fun s => edgeLag A L (z, z) (Multiplicative.ofAdd s)) t.toAdd
  apply mul_right_cancel₀ (show (29 : ℂ) ≠ 0 by norm_num)
  rw [← hf, ← hf]
  simp_rw [he]

end ConductorDescent
