module

public import RFT31PeelResidue
public import RFT31GraphPlace
public import RFT31GraphReduction
import Mathlib.RingTheory.RootsOfUnity.Minpoly

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower

variable {ρ δ ε x y u v : ℂ} {s : ℕ}

open CongruenceTorus

/-- No ramification theorem is assumed. One prime over 3 suffices to
identify the rational integers divisible by the uniformizer. -/
theorem reduce_int (hρ : IsPrimitiveRoot ρ (3 ^ (s+1))) {m : ℤ}
    (hm : cut ρ (ρ - 1) (m : ℂ)) : (m : ZMod 3) = 0 := by
  let K : Subfield ℂ := ⊤
  have hle : palette ρ ≤ integers K := by
    apply Subring.closure_le.mpr
    exact Set.singleton_subset_iff.mpr
      ⟨show ρ ∈ K by simp [K], hρ.isIntegral (pow_pos (by decide : 0 < 3) _)⟩
  obtain ⟨P, hp, hP⟩ := prime_place K Nat.prime_three
  let : P.IsPrime := hp
  let : CharP (↥(integers K) ⧸ P) 3 :=
    (CharP.charP_iff_prime_eq_zero Nat.prime_three).mpr (by
      simpa only [map_natCast] using (Ideal.Quotient.eq_zero_iff_mem (I := P)).mpr hP)
  let z : integers K := ⟨ρ, hle (color ρ)⟩
  have hz : z ^ (3 ^ (s+1)) = 1 := by
    apply Subtype.ext
    change (integers K).subtype (z ^ (3 ^ (s+1))) = (integers K).subtype 1
    rw [map_pow, map_one]
    exact hρ.pow_eq_one
  have h1 : Ideal.Quotient.mk P z = 1 := by
    apply prime_power_inj Nat.prime_three (s+1)
    rw [← map_pow, hz, map_one, one_pow]
  obtain ⟨a, ha, he⟩ := hm
  let t : integers K := ⟨a, hle ha⟩
  have h : (m : integers K) = (z - 1) * t := by
    apply Subtype.ext
    change (integers K).subtype (m : integers K) = (integers K).subtype ((z - 1) * t)
    rw [map_intCast, map_mul, map_sub, map_one]
    exact he
  have hh := congrArg (Ideal.Quotient.mk P) h
  rw [map_intCast, map_mul, map_sub, map_one, h1, sub_self, zero_mul] at hh
  exact (CharP.intCast_eq_zero_iff (ZMod 3) 3 m).mpr
    ((CharP.intCast_eq_zero_iff (↥(integers K) ⧸ P) 3 m).mp hh)

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower
