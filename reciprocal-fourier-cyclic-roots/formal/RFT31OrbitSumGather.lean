module

public import RFT31OrbitSumStatement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.T39Orbit

open BoundaryFibre NinthRoster NinthRoster.CyclicFibre T39Parity

attribute [local instance] Legendre.Kary.Signed.Laurent.FourierNewton.T39Orbit.primeOrbitStatement

variable {ω : ℂ} {x w P : Time → ℂ} {T : Finset Time} {n : ℕ} {z a : R}

theorem bitMode (P : Time → ℂ) (T : Finset Time) (i r : R) :
    (if base r ∈ T then mode P false i else 0) +
      (if alt r ∈ T then mode P true i else 0) =
    (mass T r : ℂ) * P (base i) + (diff T r : ℂ) * P (alt i) := by
  by_cases hu : base r ∈ T <;> by_cases hv : alt r ∈ T <;>
    simp [mass,diff,bit,slot,hu,hv,mode,sign,RF.T41.Fourteen.Newton.JZero.spin]; ring

theorem gather (P : Time → ℂ) (T : Finset Time) (i : R) (hz : z ≠ 0) :
    (∑ k ∈ T, if res k*i = z then mode P (parity k) i else 0) =
      if i = 0 then 0 else
        (mass T (z/i) : ℂ) * P (base i) + (diff T (z/i) : ℂ) * P (alt i) := by
  by_cases hi : i = 0
  · subst i
    simp [Ne.symm hz]
  rw [ite_eq_right hi,← bitMode]
  let f : Time → ℂ := fun k =>
    if k ∈ T then (if res k*i = z then mode P (parity k) i else 0) else 0
  have he : (∑ k, f k) =
      ∑ k ∈ T, if res k*i = z then mode P (parity k) i else 0 := by
    unfold f
    rw [← Finset.sum_filter]
    simp
  rw [← he,T39Parity.split]
  have hh (b : Bool) (r : R) :
      f (slot b r) = if slot b r ∈ T then (if r = z/i then mode P b i else 0) else 0 := by
    simp only [f, (T39Parity.unpack b r).1, (T39Parity.unpack b r).2, eq_div_iff hi]
  have hf (r : R) : f (base r) + f (alt r) =
      (if base r ∈ T then (if r = z/i then mode P false i else 0) else 0) +
      (if alt r ∈ T then (if r = z/i then mode P true i else 0) else 0) :=
    congrArg₂ (· + ·) (hh false r) (hh true r)
  rw [Finset.sum_eq_single (z/i)]
  · rw [hf]
    simp
  · intro j _ hj
    rw [hf]
    simp [hj]
  · exact fun h => (h (Finset.mem_univ _)).elim

end Legendre.Kary.Signed.Laurent.FourierNewton.T39Orbit
