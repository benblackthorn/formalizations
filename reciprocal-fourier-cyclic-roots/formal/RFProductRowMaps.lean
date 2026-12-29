module

public import RFC2pDigitsVisible
public import Mathlib.RingTheory.Ideal.Quotient.Operations

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductRow

open Module

variable (k : Type*) [Field k] {S : Type*} [CommRing S] [Algebra k S] (t f : S)

/-- Principal quotient obtained by setting one element to zero. -/
abbrev Cut := @Legendre.Kary.Signed.C2pNewton.Digits.Residue

/-- The left arrow must multiply representatives by t. -/
@[expose] noncomputable def times : Cut f →ₗ[k] Cut (t * f) :=
  let m : S →ₗ[S] Cut (t * f) :=
    ((Ideal.Quotient.mkₐ S (Ideal.span {t * f})).toLinearMap.comp (LinearMap.mulLeft S t))
  let h : m f = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self (t * f))
  (Submodule.liftQSpanSingleton f m h).restrictScalars k

theorem times_mk (a : S) :
    times k t f (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (t * a) :=
  rfl

/-- Canonical map from the quotient by a product to the quotient by its first factor. -/
@[expose] noncomputable def drop : Cut (t * f) →ₗ[k] Cut t :=
  (Ideal.Quotient.factorₐ k (show Ideal.span {t * f} ≤ Ideal.span {t} from
    (Ideal.span_singleton_le_iff_mem _).mpr
      (Ideal.mem_span_singleton.mpr (dvd_mul_right t f)))).toLinearMap

theorem drop_mk (a : S) :
    drop k t f (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ a :=
  rfl

theorem onto : Function.Surjective (drop k t f) := by
  intro y
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨Ideal.Quotient.mk _ a, drop_mk k t f a⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductRow
