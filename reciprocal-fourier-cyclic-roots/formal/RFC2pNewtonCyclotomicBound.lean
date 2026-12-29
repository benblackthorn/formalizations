module

public import RFC2pNewtonConjugateBound
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Data.Int.NatAbs
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.RingTheory.Norm.Transitivity

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.C2pNewton

open scoped BigOperators NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- A multiplicative natural number, including at zero. -/
noncomputable def integralNorm (K : Type*) [Field K] :
    (𝓞 K) →* ℕ :=
  Int.natAbsHom.toMonoidHom.comp (Algebra.norm ℤ)

/-- Complex embedding restricted to the ring of integers. -/
@[expose] noncomputable def complexEmbedding (σ : K →ₐ[ℚ] ℂ) : (𝓞 K) →+* ℂ :=
  σ.toRingHom.comp (algebraMap (𝓞 K) K)

theorem integralNorm_pos_direction (x : 𝓞 K) :
    integralNorm K x = 0 → x = 0 := by
  change (Algebra.norm ℤ x).natAbs = 0 → x = 0
  intro h
  exact Algebra.norm_eq_zero_iff.mp (Int.natAbs_eq_zero.mp h)

theorem integralNorm_embeddings (x : 𝓞 K) :
    (integralNorm K x : ℝ) = ∏ σ : K →ₐ[ℚ] ℂ, ‖complexEmbedding σ x‖ := by
  change ((Algebra.norm ℤ x).natAbs : ℝ) = ∏ σ : K →ₐ[ℚ] ℂ, ‖σ (x : K)‖
  rw [← norm_prod, ← Algebra.norm_eq_prod_embeddings, ← Algebra.coe_norm_int,
    map_intCast, Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs]

variable {p t : ℕ} [hp : Fact p.Prime] [IsCyclotomicExtension {p} ℚ K]

theorem embedding_count (ht : p = 2*t+1) :
    Fintype.card (K →ₐ[ℚ] ℂ) = 2*t := by
  rw [AlgHom.card, IsCyclotomicExtension.Rat.finrank p K,
    Nat.totient_prime hp.out, ht, Nat.add_sub_cancel]

theorem integralNorm_uniformizer {w : K} (hw : IsPrimitiveRoot w p) (hodd : p ≠ 2) :
    integralNorm K (hw.toInteger-1) = p := by
  change (Algebra.norm ℤ (hw.toInteger-1)).natAbs = p
  rw [hw.norm_toInteger_sub_one_of_prime_ne_two' hodd, Int.natAbs_natCast]

end Legendre.Kary.Signed.C2pNewton
