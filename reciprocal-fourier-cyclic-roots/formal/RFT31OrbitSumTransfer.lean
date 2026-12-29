module

public import RFT31OrbitSumRoot
public import RFT31HalfTransfer

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.T39Orbit

open BoundaryFibre NinthRoster NinthRoster.CyclicFibre T39Parity

variable {ω : ℂ} {x w P : Time → ℂ} {T : Finset Time} {n : ℕ} {z a : R}

open ThreePower.Circle.Finite29.HalfGuard

theorem root26 (hω : IsPrimitiveRoot ω 26) (k h : Time) : forward ω k h ^ 26 = 1 := by
  rw [forward,CongruenceTorus.pow_flip _ h.val 26,
    CongruenceTorus.pow_flip _ k.val 26,hω.pow_eq_one,one_pow,one_pow]

theorem oneShift (hω : IsPrimitiveRoot ω 26) {v : ℂ} (hv : v ^ 3 = 1)
    (a : R) (k h : Time) :
    follows 78 (power a) (forward ω k h * v) (forward ω (turn a k) h * v) := by
  have h₁ : forward ω k h ^ 78 = 1 := by
    rw [show 78 = 26*3 by decide,pow_mul,root26 hω,one_pow]
  have h₂ : v ^ 78 = 1 := by
    rw [show 78 = 3*26 by decide,pow_mul,hv,one_pow]
  have hz : (forward ω k h*v)^78 = 1 := by rw [mul_pow,h₁,h₂,mul_one]
  have hfix : v ^ power a = v := by
    rw [← CongruenceTorus.periodic hv (power a),exponentClass,pow_one]
  have hu := follow_root hz (power a)
  rw [mul_pow,hfix,← raised hω] at hu
  exact hu

theorem oneLag (hω : IsPrimitiveRoot ω 26) (hx : ∀ i, x i ^ 3 = 1)
    (a : R) (k h : Time) :
    follows 78 (power a) (forward ω k h * period x h)
      (forward ω (turn a k) h * period x h) := by
  simp only [period,Finset.mul_sum]
  apply follow_sum
  intro i _
  exact oneShift hω (by rw [div_pow,hx,hx,div_one]) a k h

theorem subtotalTransfer (hω : IsPrimitiveRoot ω 26) (hs : rowSource ω P w)
    (T : Finset Time) (a : R) :
    follows 78 (power a) (∑ k ∈ T, w k) (subtotal w T a) := by
  obtain ⟨⟨x,hx,rfl⟩,rfl,_,_⟩ := hs
  apply follow_sum
  intro k _
  apply follow_sum
  intro h _
  exact oneLag hω hx a k h

theorem atUnits (hω : IsPrimitiveRoot ω 26) (hs : rowSource ω P w)
    (ht : (∑ k ∈ T, w k) = 26 * (n : ℂ)) (ha : a ≠ 0) :
    subtotal w T a = 26 * (n : ℂ) := by
  have he : (∑ k ∈ T, w k) = ((26*n : ℕ) : ℂ) := by rw [ht,Nat.cast_mul,Nat.cast_ofNat]
  have hu := follow_value (by decide : 0 < 78) (exponentUnit a ha) (subtotalTransfer hω hs T a) he
  rw [Nat.cast_mul,Nat.cast_ofNat] at hu
  exact hu

end Legendre.Kary.Signed.Laurent.FourierNewton.T39Orbit
