module

public import RFT31ChannelsCenter

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.T39Channels

open BoundaryFibre NinthRoster NinthRoster.CyclicFibre T39Parity T39Orbit

variable {ω u : ℂ} {w P : Time → ℂ} {T : Finset Time} {n : ℕ}
  {z i : R} {d b c : Bool}

attribute [local instance] Legendre.Kary.Signed.Laurent.FourierNewton.T39Orbit.primeOrbitStatement

/-- Combined even and odd half contribution at a nonzero index. -/
abbrev halfTerm (d : Bool) (T : Finset Time) (z i : R) :=
  if i = 0 then (0 : ℤ) else
    mass T (z/i) * halfE d i + diff T (z/i) * halfO d i

/-- Sum of the half contributions over the thirteen residues. -/
abbrev halfTotal (d : Bool) (T : Finset Time) (z : R) := ∑ i, halfTerm d T z i

theorem oneTerm (d : Bool) (T : Finset Time) (z i : R) :
    realTerm d T z i = (if i = 1 then diff T z else 0) +
      2 * halfTerm d T z i + correction d T z i := by
  by_cases hi : i = 0
  · subst i
    simp [realTerm,halfTerm,correction]
  rw [realTerm,halfTerm,correction,ite_eq_right hi,ite_eq_right hi,ite_eq_right hi,
    skewO,← twiceEven d i,pivot]
  by_cases h : i = 1
  · subst i
    rw [div_one,ite_eq_left rfl,ite_eq_left rfl]
    ring
  · rw [ite_eq_right h,ite_eq_right h]
    ring

theorem twiceHalf (hf : flat d T n) (z : R) :
    realSum d T z = diff T z + 2 * halfTotal d T z := by
  simp only [realSum,oneTerm,Finset.sum_add_distrib,cancelSkew hf,add_zero]
  rw [← Finset.mul_sum]
  simp [halfTotal]

theorem oddDiff (hf : flat d T n) (hc : T.card = 13) (hz : z ≠ 0) : diff T z % 2 = 1 := by
  have h := (hf z hz).1
  rw [twiceHalf hf,residue,hc] at h
  omega

theorem oneBit (hf : flat d T n) (hc : T.card = 13) (hz : z ≠ 0) :
    mass T z = 1 ∧ (diff T z = 1 ∨ diff T z = -1) := by
  have ho := oddDiff hf hc hz
  by_cases he : slot false z ∈ T <;> by_cases hu : slot true z ∈ T <;>
    simp [mass,diff,bit,he,hu] at ho ⊢

end Legendre.Kary.Signed.Laurent.FourierNewton.T39Channels
