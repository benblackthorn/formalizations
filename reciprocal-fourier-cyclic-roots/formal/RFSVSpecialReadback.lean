module

public import RFSVSpecialRoots
public import RFSVSpecialFraction

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Special

open Polynomial Koszul

variable {k ι B : Type*} [Field k] [CommRing B] [Algebra k B] [Algebra k[X] B]
  [IsScalarTower k k[X] B] (F H : ι → MvPolynomial ι k) (ε : k)
  {u : Total F H} {v : B} (e : Localization.Away u ≃ₐ[k[X]] Localization.Away v)

attribute [local instance] prime_at_char

theorem root_of_character (β : AtLevel ε B →ₐ[k] k) (hv : β (reduceAt ε B v) ≠ 0) :
    ∃ (q : ι → k) (hq : ∀ i, MvPolynomial.eval q (fixedRows F H ε i) = 0),
      Paired ε e (levelEval F H ε q hq) β := by
  obtain ⟨α, ha⟩ := pair_exists_left e β hv
  obtain ⟨q, hq, rfl⟩ := identify_level F H ε α
  exact ⟨q, hq, ha⟩

omit [IsScalarTower k k[X] B] in
theorem matching_root_unique (β : AtLevel ε B →ₐ[k] k) (p q : ι → k)
    (hp : ∀ i, MvPolynomial.eval p (fixedRows F H ε i) = 0)
    (hq : ∀ i, MvPolynomial.eval q (fixedRows F H ε i) = 0)
    (ha : Paired ε e (levelEval F H ε p hp) β)
    (hb : Paired ε e (levelEval F H ε q hq) β) : p = q :=
  level_injective F H ε p q hp hq (ha.unique_left hb)

/-- Full same-root readback. The target is the localization of the finite
model's actual ε-fibre, not the residue field at its character. -/
theorem factor_readback (huv : e (openMap u u) = openMap v v)
    (β : AtLevel ε B →ₐ[k] k) (q : ι → k)
    (hq : ∀ i, MvPolynomial.eval q (fixedRows F H ε i) = 0)
    (h : Paired ε e (levelEval F H ε q hq) β)
    (S : Type*) [CommRing S] [Algebra k S] [Algebra (MvPolynomial ι k) S]
    [IsScalarTower k (MvPolynomial ι k) S]
    [IsLocalization (charPoint (MvPolynomial.aeval (R := k) q)).asIdeal.primeCompl S] :
    IsUnit (germ β (reduceAt ε B v)) ∧
    ∃ E : (S ⧸ rowsIn S (fixedRows F H ε)) ≃ₐ[k] AtCharacter β,
      ∀ (g : MvPolynomial ι k) (m : ℕ) (y : B),
        e (openMap u (totalClass F H (up g))) * openMap v v ^ m = openMap v y →
        E (Ideal.Quotient.mk _ (algebraMap (MvPolynomial ι k) S g)) *
          germ β (reduceAt ε B v) ^ m = germ β (reduceAt ε B y) := by
  obtain ⟨a, ha⟩ := point_to_level F H ε q hq S
  obtain ⟨b, hb⟩ := h.fraction huv
  refine ⟨h.unit, a.trans b, fun g m y he => ?_⟩
  rw [AlgEquiv.trans_apply, ha]
  exact hb _ m y he

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Special
