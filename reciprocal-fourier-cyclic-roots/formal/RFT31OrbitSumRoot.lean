module

public import RFT31OrbitSumCRT

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.T39Orbit

open BoundaryFibre NinthRoster NinthRoster.CyclicFibre T39Parity

variable {ω : ℂ} {x w P : Time → ℂ} {T : Finset Time} {n : ℕ} {z a : R}

theorem rootPrimitive (hω : IsPrimitiveRoot ω 26) : IsPrimitiveRoot (root ω) 13 := by
  have h : IsPrimitiveRoot (ω^2) 13 := hω.pow_of_dvd (by decide : (2 : ℕ) ≠ 0) (by decide)
  have hh := h.pow_of_coprime 7 (by decide)
  rw [← pow_mul] at hh
  exact hh

theorem raised (hω : IsPrimitiveRoot ω 26) (a : R) (k j : Time) :
    forward ω (turn a k) j = (forward ω k j) ^ power a := by
  have ht : turn a k = ((k.val*power a : ℕ) : Time) := by
    rw [turnMult,Nat.cast_mul,ZMod.natCast_zmod_val,mul_comm]
  have he : ω ^ (turn a k).val = (ω ^ k.val) ^ power a := by
    rw [ht,ZMod.val_natCast,CongruenceTorus.periodic hω.pow_eq_one,pow_mul]
  rw [forward,forward,he,CongruenceTorus.pow_flip _ (power a) j.val]

theorem rootBase (hω : IsPrimitiveRoot ω 26) (i : R) :
    ω ^ (base i).val = root ω ^ i.val := by
  have he : base i = ((14*i.val : ℕ) : Time) := by rw [base,Nat.cast_mul,Nat.cast_ofNat]
  rw [he,ZMod.val_natCast,CongruenceTorus.periodic hω.pow_eq_one,pow_mul,root]

theorem twistedBase (hω : IsPrimitiveRoot ω 26) (a : R) (k : Time) (i : R) :
    forward ω (turn a k) (base i) = ch ω a (res k * i) := by
  have he : turn a k * base i = base (a*(res k*i)) := by
    rw [turn,slotBase,mul_assoc]
  calc
    _ = ω ^ (turn a k * base i).val := by
      conv_rhs => rw [ZMod.val_mul, CongruenceTorus.periodic hω.pow_eq_one, pow_mul]
    _ = root ω ^ (a*(res k*i)).val := by rw [he,rootBase hω]
    _ = _ := by
      rw [ZMod.val_mul,CongruenceTorus.periodic (rootPrimitive hω).pow_eq_one,pow_mul,
        ch,CongruenceTorus.character]

theorem readTurn (hω : IsPrimitiveRoot ω 26) (P : Time → ℂ) (a : R) (k : Time) :
    read (forward ω) P (turn a k) =
      ∑ i : R, ch ω a (res k*i) * mode P (parity k) i := by
  rw [BoundaryFibre.read,T39Parity.split]
  apply Finset.sum_congr rfl
  intro i _
  rw [alt,(forwardChart hω).1,turnParity,twistedBase hω,mode,mul_add,
    mul_comm (sign _),mul_assoc]

end Legendre.Kary.Signed.Laurent.FourierNewton.T39Orbit
