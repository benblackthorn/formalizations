module

public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.Field.ZMod

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P17

/-- A prime of the same integral ambient ring over any chosen rational prime.
Neither étaleness nor any restriction on ramification is required. -/
theorem place (A : Type) [CommRing A] [IsDomain A] [CharZero A]
    [Algebra.IsIntegral ℤ A] (p : ℕ) (hp : p.Prime) :
    ∃ Q : Ideal A, Q.IsPrime ∧ CharP (A ⧸ Q) p := by
  let : Fact p.Prime := ⟨hp⟩
  let P : Ideal ℤ := RingHom.ker (Int.castRingHom (ZMod p))
  let : P.IsPrime := RingHom.ker_isPrime (Int.castRingHom (ZMod p))
  have hpP : (p : ℤ) ∈ P := by
    apply RingHom.mem_ker.mpr
    rw [map_natCast, ZMod.natCast_self]
  have hi : RingHom.ker (algebraMap ℤ A) ≤ P := by
    intro n hn
    rw [RingHom.mem_ker] at hn
    change (n : A) = 0 at hn
    have he : n = 0 := by simpa using hn
    rw [he]
    exact P.zero_mem
  obtain ⟨Q, hprime, hQ⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain P hi
  let : Q.IsPrime := hprime
  have hpQ : (p : A) ∈ Q := by
    have h : (p : ℤ) ∈ Q.under ℤ := by rw [hQ]; exact hpP
    change algebraMap ℤ A (p : ℤ) ∈ Q at h
    rwa [map_natCast] at h
  refine ⟨Q, hprime, (CharP.charP_iff_prime_eq_zero hp).mpr ?_⟩
  rw [← map_natCast (Ideal.Quotient.mk Q)]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hpQ

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P17
