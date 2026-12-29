module

public import RFT31GraphStatement
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.Algebra.Field.ZMod

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus

/-- Existence of a place for the positive controls. This is not a hypothesis
of the rank proof. -/
theorem prime_place (K : Subfield ℂ) {q : ℕ} (hq : q.Prime) :
    ∃ P : Ideal (integers K), P.IsPrime ∧ (q : integers K) ∈ P := by
  let : Fact q.Prime := ⟨hq⟩
  let f := Int.castRingHom (ZMod q)
  let I := RingHom.ker f
  let : I.IsPrime := RingHom.ker_isPrime f
  have hi : (q : ℤ) ∈ I := by
    change f (q : ℤ) = 0
    rw [map_natCast, ZMod.natCast_self]
  let : Algebra.IsIntegral ℤ ↥(integers K) := by
    refine ⟨fun z => ?_⟩
    apply (isIntegral_algHom_iff (integers K).subtype.toIntAlgHom
      (show Function.Injective (integers K).subtype.toIntAlgHom from
        fun _ _ h => Subtype.ext h)).mp
    exact z.property.2
  have hh : RingHom.ker (algebraMap ℤ (integers K)) ≤ I := by
    rw [(RingHom.injective_iff_ker_eq_bot _).mp
      (show Function.Injective (algebraMap ℤ (integers K)) from Int.cast_injective)]
    exact bot_le
  obtain ⟨P, hp, he⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain I hh
  have hu : (q : ℤ) ∈ P.under ℤ := by rw [he]; exact hi
  change algebraMap ℤ (integers K) (q : ℤ) ∈ P at hu
  exact ⟨P, hp, by simpa only [map_natCast] using hu⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus
