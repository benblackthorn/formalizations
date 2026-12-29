module

public import RFT31OrbitSumRoot

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.T39Orbit

open BoundaryFibre NinthRoster NinthRoster.CyclicFibre T39Parity

variable {ω : ℂ} {x w P : Time → ℂ} {T : Finset Time} {n : ℕ} {z a : R}

theorem orthogonal (hω : IsPrimitiveRoot ω 26) (z i : R) :
    (∑ a : R, ch ω a (-z) * ch ω a i) = if i = z then 13 else 0 := by
  have he : -z+i = 0 ↔ i = z := by rw [add_comm,← sub_eq_add_neg,sub_eq_zero]
  simp only [ch,← CongruenceTorus.character_add (rootPrimitive hω),
    CongruenceTorus.character_total (rootPrimitive hω),he,Nat.cast_ofNat]

theorem oneLabel (hω : IsPrimitiveRoot ω 26) (P : Time → ℂ) (z : R) (k : Time) :
    (∑ a : R, ch ω a (-z) * read (forward ω) P (turn a k)) =
      13 * ∑ i : R, if res k*i = z then mode P (parity k) i else 0 := by
  simp only [readTurn hω,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_mul,orthogonal hω]
  by_cases h : res k*i = z <;> simp

theorem sumLabels (hω : IsPrimitiveRoot ω 26) (hP : read (forward ω) P = w)
    (z : R) (T : Finset Time) :
    (∑ a : R, ch ω a (-z) * subtotal w T a) =
      13 * ∑ i : R, ∑ k ∈ T, if res k*i = z then mode P (parity k) i else 0 := by
  unfold subtotal
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_comm (s := Finset.univ) (t := T)]
  apply Finset.sum_congr rfl
  intro k _
  rw [← hP, oneLabel hω, Finset.mul_sum]

end Legendre.Kary.Signed.Laurent.FourierNewton.T39Orbit
