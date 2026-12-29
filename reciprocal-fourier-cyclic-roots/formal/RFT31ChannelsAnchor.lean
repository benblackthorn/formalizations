module

public import RFT31ChannelsDecompose

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.T39Channels

open BoundaryFibre NinthRoster NinthRoster.CyclicFibre T39Parity T39Orbit

variable {ω u : ℂ} {w P : Time → ℂ} {T : Finset Time} {n : ℕ}
  {z i : R} {d b c : Bool}

theorem massSum (T : Finset Time) : (∑ i, mass T i) = (T.card : ℤ) := by
  have he (i : R) : mass T i =
      ((↑((if base i ∈ T then 1 else 0) + (if alt i ∈ T then 1 else 0) : ℕ)) : ℤ) := by
    simp [mass,bit,slot]
  simp only [he,← Nat.cast_sum,← splitCard]

theorem singleAnchor (hf : flat d T n) (hc : T.card = 13) : mass T 0 = 1 := by
  have he (i : R) : mass T i = 1 + if i = 0 then (mass T 0 - 1) else 0 := by
    by_cases hi : i = 0
    · subst i
      rw [ite_eq_left rfl]
      omega
    rw [(oneBit hf hc hi).1,ite_eq_right hi,add_zero]
  have h := massSum T
  rw [Finset.sum_congr rfl (fun i _ => he i),Finset.sum_add_distrib,hc] at h
  simp [R,ZMod.card] at h
  omega

end Legendre.Kary.Signed.Laurent.FourierNewton.T39Channels
