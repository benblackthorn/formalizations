module

public import RFT31ChannelsBasis

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.T39Channels

open BoundaryFibre NinthRoster NinthRoster.CyclicFibre T39Parity T39Orbit

variable {ω u : ℂ} {w P : Time → ℂ} {T : Finset Time} {n : ℕ}
  {z i : R} {d b c : Bool}

theorem channelParts (hp : signedTable d u P) (T : Finset Time) (z : R) :
    coefficient P T z = (realSum d T z : ℂ) + (imagSum d T z : ℂ)*u := by
  rw [coefficient,realSum,imagSum,Int.cast_sum,Int.cast_sum,
    Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i = 0
  · simp [realTerm,imagTerm,hi]
  simp only [realTerm,imagTerm,ite_eq_right hi,hp.1,hp.2,Int.cast_add,Int.cast_mul]
  ring

theorem channelFlat (hω : IsPrimitiveRoot ω 26) (hu : IsPrimitiveRoot u 3)
    (hs : rowSource ω P w) (hp : signedTable d u P)
    (ht : (∑ k ∈ T, w k) = 26 * (n : ℂ)) : flat d T n := by
  intro z hz
  have he := constantChannels hω hs ht hz
  rw [channelParts hp] at he
  have h : ((↑(13 * realSum d T z - residue T n : ℤ)) : ℂ) +
      ((↑(13 * imagSum d T z : ℤ)) : ℂ)*u = 0 := by
    simp only [Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
    linear_combination he
  obtain ⟨h₁,h₂⟩ := independent hu h
  exact ⟨sub_eq_zero.mp h₁,by omega⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.T39Channels
