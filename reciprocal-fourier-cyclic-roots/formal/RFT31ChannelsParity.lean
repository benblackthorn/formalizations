module

public import RFT31ChannelsDecompose

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.T39Channels

open BoundaryFibre NinthRoster NinthRoster.CyclicFibre T39Parity T39Orbit

variable {ω u : ℂ} {w P : Time → ℂ} {T : Finset Time} {n : ℕ}
  {z i : R} {d b c : Bool}

attribute [local instance] Legendre.Kary.Signed.Laurent.FourierNewton.T39Orbit.primeOrbitStatement

/-- Half-total modulo two is independent of the nonzero channel. -/
abbrev constantTerm (d : Bool) (i : R) : ℤ :=
  if i = 0 then 0 else halfE d i + halfO d i

/-- Negative odd half contribution unless the index vanishes or the imbalance is one. -/
abbrev offset (d : Bool) (T : Finset Time) (z i : R) : ℤ :=
  if i = 0 then 0 else if diff T (z/i) = 1 then 0 else -halfO d i

theorem oneOffset (hf : flat d T n) (hc : T.card = 13) (hz : z ≠ 0) (i : R) :
    halfTerm d T z i = constantTerm d i + 2 * offset d T z i := by
  by_cases hi : i = 0
  · simp [hi,halfTerm,constantTerm,offset]
  have h₁ := oneBit hf hc (div_ne_zero hz hi)
  rw [halfTerm,constantTerm,offset,ite_eq_right hi,ite_eq_right hi,ite_eq_right hi,h₁.1]
  rcases h₁.2 with h|h <;> rw [h]
  · rw [ite_eq_left rfl]
    ring
  · rw [ite_eq_right (by decide : (-1 : ℤ) ≠ 1)]
    ring

theorem withOffset (hf : flat d T n) (hc : T.card = 13) (hz : z ≠ 0) :
    realSum d T z = diff T z + 2 * ((∑ i, constantTerm d i) + 2 * ∑ i, offset d T z i) := by
  rw [twiceHalf hf,halfTotal]
  simp only [oneOffset hf hc hz,Finset.sum_add_distrib,Finset.mul_sum]

theorem uniform (hf : flat d T n) (hc : T.card = 13) (hz : z ≠ 0) :
    diff T z = diff T 1 := by
  have he := (hf z hz).1.trans (hf 1 one_ne_zero).1.symm
  rw [withOffset hf hc hz,withOffset hf hc one_ne_zero] at he
  have h₁ := (oneBit hf hc hz).2
  have h₂ := (oneBit hf hc one_ne_zero).2
  omega

end Legendre.Kary.Signed.Laurent.FourierNewton.T39Channels
