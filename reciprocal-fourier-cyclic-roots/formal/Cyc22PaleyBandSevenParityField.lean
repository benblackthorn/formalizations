module

public import Cyc22PaleyBandSevenParityInverse
public import Cyc22PrimeSpecialize
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Data.ZMod.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace Parity

open Legendre.Kary.Signed.C22PrimeNewton (atValue atValue_X)

variable {K : Type*} [Field K]

/-- Only existence in characteristic two is used. No root is
represented numerically or selected by testing Fourier matrices. -/
theorem has_binary_wave (L : Type*) [Field L] [CharP L 2] [IsAlgClosed L] :
    ∃ w : Wave L, ∀ l, l ≠ 0 → IsPrimitiveRoot (w.cell l) 11 := by
  have n : NeZero ((11 : ℕ) : L) :=
    ⟨by simpa only [Nat.cast_ofNat,binary_eleven] using (one_ne_zero : (1 : L) ≠ 0)⟩
  have hd : (Polynomial.cyclotomic 11 L).degree ≠ 0 := by
    rw [Polynomial.degree_cyclotomic,Nat.totient_prime (by decide : Nat.Prime 11)]
    decide
  obtain ⟨ξ,hξ⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic 11 L) hd
  have hp : IsPrimitiveRoot ξ 11 := Polynomial.isRoot_cyclotomic_iff.mp hξ
  let g := fun x : F => ξ ^ x.val
  have hg : ∀ a b, g (a+b) = g a * g b := by
    intro a b
    have hr (m : ℕ) : ξ ^ (m%11) = ξ ^ m := by
      calc
        _ = ξ ^ (m%11) * (ξ^11)^(m/11) := by rw [hp.pow_eq_one,one_pow,mul_one]
        _ = _ := by rw [← pow_mul,← pow_add,Nat.mod_add_div]
    change ξ ^ (a+b).val = ξ ^ a.val * ξ ^ b.val
    rw [ZMod.val_add,hr,pow_add]
  have hi : Function.Injective g :=
    fun _ _ h => ZMod.val_injective 11 (hp.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h)
  refine ⟨⟨g,by simp [g],hg,hi⟩,?_⟩
  intro l hl
  change IsPrimitiveRoot (ξ^l.val) 11
  apply hp.pow_of_coprime l.val
  apply Nat.Coprime.symm
  apply (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 11)).mpr
  intro hm
  have hz : l.val = 0 := by
    have ht := ZMod.val_lt l
    have hx := Nat.mod_eq_zero_of_dvd hm
    rwa [Nat.mod_eq_of_lt ht] at hx
  exact hl (ZMod.val_injective 11 (hz.trans ZMod.val_zero.symm))

/-- Specialize a *polynomial*, never a vector coming from its kernel. -/
theorem specialize_primitive {ω : ℂ} (hω : IsPrimitiveRoot ω 11)
    {P : Polynomial ℤ} (hz : atValue ω P = 0)
    {ξ : K} (hξ : IsPrimitiveRoot ξ 11) : atValue ξ P = 0 := by
  have hd : Polynomial.cyclotomic 11 ℤ ∣ P := by
    rw [Polynomial.cyclotomic_eq_minpoly hω (by decide)]
    exact minpoly.isIntegrallyClosed_dvd (hω.isIntegral (by decide)) hz
  have hx : atValue ξ (Polynomial.cyclotomic 11 ℤ) = 0 := by
    change Polynomial.aeval (R := ℤ) ξ (Polynomial.cyclotomic 11 ℤ) = 0
    simpa [Polynomial.aeval_def,Polynomial.eval₂_eq_eval_map,Polynomial.IsRoot.def]
      using hξ.isRoot_cyclotomic (by decide)
  obtain ⟨Q,he⟩ := hd
  rw [he,map_mul,hx,zero_mul]

end Parity

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
