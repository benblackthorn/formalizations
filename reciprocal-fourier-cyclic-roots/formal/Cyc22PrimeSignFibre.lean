module

public import Cyc22PrimeSignDigits
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.C22PrimeNewton

open scoped BigOperators
open Legendre.Kary.Signed.C2pNewton

noncomputable section

attribute [local instance] primeFact

variable {P N : Finset F}

theorem signed_zero (b : BalancedSigns P N) : signedWord P N 0 = 0 := by
  simp [signedWord,digitWord,b.pos,b.neg]

theorem signed_ne (b : BalancedSigns P N) {t : F} (ht : t ≠ 0) :
    signedWord P N t ≠ 0 := by
  have hp : 0 < P.card := by rw [b.pos]; decide
  obtain ⟨u,hu⟩ := Finset.card_pos.mp hp
  have he := (pos_iff b ht (u*t)).mpr (Finset.mem_image.mpr ⟨u,hu,rfl⟩)
  intro hz
  rw [hz,Polynomial.coeff_zero] at he
  exact zero_ne_one he

private theorem pushed_prod (b : BalancedSigns P N) {t : F} (ht : t ≠ 0) :
    (∏ i ∈ pushed P t, i) = (∏ u ∈ P, u) * t^5 := by
  have hi : Function.Injective (fun u : F => u*t) := by
    intro u v h
    exact mul_right_cancel₀ ht h
  rw [pushed,Finset.prod_image hi.injOn,Finset.prod_mul_distrib,Finset.prod_const,b.pos]

/-- Zero arguments are included: membership of a centre in the
omitted set does not invalidate this implication. -/
theorem sign_fibre {w : ℂ} (hw : IsPrimitiveRoot w 11)
    (b : BalancedSigns P N) {t v : F} (h : spectrum w P N t = spectrum w P N v) :
    t^5 = v^5 := by
  have he := signed_eq hw h
  by_cases ht : t = 0
  · rw [ht,signed_zero b] at he
    have hv : v = 0 := by
      by_contra hn
      exact signed_ne b hn he.symm
    rw [ht,hv]
  have hv : v ≠ 0 := by
    intro hz
    rw [hz,signed_zero b] at he
    exact signed_ne b ht he
  have hs : pushed P t = pushed P v := by
    apply Finset.ext
    intro i
    rw [← pos_iff b ht,← pos_iff b hv,he]
  have hn : (∏ u ∈ P, u) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr ?_
    intro u hu huz
    exact b.nz (huz ▸ hu)
  apply mul_left_cancel₀ hn
  rw [← pushed_prod b ht,← pushed_prod b hv,hs]

end

end Legendre.Kary.Signed.C22PrimeNewton
