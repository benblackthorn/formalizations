module

public import Cyc22PaleyChannels
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

open Legendre.Kary.Signed.C22PrimeNewton (signedWord digit_coeff)

variable {P N : Keys} {t v : F}

/-- The coefficient test is also valid when the two words have
different sizes. Both arguments in this test are required nonzero. -/
private theorem coefficient_one (hd : Disjoint P N) (ht : t ≠ 0) (i : F) :
    (signedWord P N t).coeff i.val = 1 ↔ i ∈ pushed P t := by
  rw [signedWord,Polynomial.coeff_sub,digit_coeff P ht,digit_coeff N ht]
  by_cases h : i ∈ pushed P t
  · have hn : i ∉ pushed N t := by
      intro hk
      obtain ⟨u,hu,he⟩ := Finset.mem_image.mp h
      obtain ⟨z,hz,hf⟩ := Finset.mem_image.mp hk
      have huz : u = z := mul_right_cancel₀ ht (he.trans hf.symm)
      exact Finset.disjoint_left.mp hd hu (huz.symm ▸ hz)
    simp [h,hn]
  · by_cases hn : i ∈ pushed N t <;> simp [h,hn]

private theorem product_six (hp : P.card = 6) (ht : t ≠ 0) :
    (∏ i ∈ pushed P t, i) = (∏ i ∈ P, i) * t^6 := by
  have hi : Function.Injective (fun i : F => i*t) :=
    fun _ _ e => mul_right_cancel₀ ht e
  rw [pushed,Finset.prod_image hi.injOn,Finset.prod_mul_distrib,Finset.prod_const,hp]

theorem sixth_at_collision {w : ℂ} (hw : IsPrimitiveRoot w 11)
    (hp : P.card = 6) (ha : Disjoint P N) (hn : 0 ∉ P) (ht : t ≠ 0) (hv : v ≠ 0)
    (he : spectrum w P N t = spectrum w P N v) : t^6 = v^6 := by
  have hd : pushed P t = pushed P v := by
    apply Finset.ext
    intro i
    rw [← coefficient_one ha ht,← coefficient_one ha hv,signed_eq hw he]
  have hz : (∏ i ∈ P, i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi e => hn (e ▸ hi)
  apply mul_left_cancel₀ hz
  rw [← product_six hp ht,← product_six hp hv,hd]

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
