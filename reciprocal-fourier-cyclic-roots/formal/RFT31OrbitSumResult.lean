module

public import RFT31OrbitSumAnchor
public import RFT31OrbitSumProjection
public import RFT31OrbitSumGather

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.T39Orbit

open BoundaryFibre NinthRoster NinthRoster.CyclicFibre T39Parity

attribute [local instance] Legendre.Kary.Signed.Laurent.FourierNewton.T39Orbit.primeOrbitStatement

variable {ω : ℂ} {x w P : Time → ℂ} {T : Finset Time} {n : ℕ} {z a : R}

/-- Every nonzero multiplicative channel has the same integral numerator.
The a=0 term is not a Galois automorphism. -/
theorem constantChannels (hω : IsPrimitiveRoot ω 26) (hs : rowSource ω P w)
    (ht : (∑ k ∈ T, w k) = 26 * (n : ℂ)) (hz : z ≠ 0) :
    13 * coefficient P T z = (residue T n : ℂ) := by
  rw [← projectAnchor hω hs ht hz,sumLabels hω hs.2.1]
  exact congrArg (fun c : ℂ => 13*c) (Finset.sum_congr rfl
    (fun i _ => (gather P T i hz).symm))

end Legendre.Kary.Signed.Laurent.FourierNewton.T39Orbit
