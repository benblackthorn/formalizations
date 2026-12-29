module

public import Cyc22PaleyReverseFour
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.BooleanAlgebra

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {C : Keys} {L : Signal} {h : F}

/-- Choose the pivot among the four actual missing plus frequencies,
then translate by the first hole. Only the pivot coefficient need be
nonzero. The three other coefficients are not presumed nonzero. -/
theorem reverse_origin (hc : C.card = 7) (hz : Zeros C (ft q L)) (hn : L ≠ 0)
    (hh : ∀ t, reverseRaw q L t h = 0) :
    ∃ t a b c : F, ReverseAxes a b c ∧ ∃ α β γ : ℂ, α ≠ 0 ∧
      ∀ i, reverseLine q a b c α β γ (i-h) = reverseRaw q L t i := by
  obtain ⟨p,hp,h₁⟩ := reverse_pivot hn hz
  have he : ((Cᶜ).erase p).card = 3 := by rw [Finset.card_erase_of_mem hp,key_compl,hc]
  obtain ⟨t,u,w,htu,htw,huw,e⟩ := reverse_three he
  refine ⟨t,t-p,t-u,t-w,reverse_axes e htu htw huw,
    probe q L t h p,probe q L t h u,probe q L t h w,mul_ne_zero h₁ (capWave_ne q _),?_⟩
  intro i
  unfold reverseLine
  rw [← reverse_difference,← reverse_difference,← reverse_difference]
  calc
    _ = reverseRaw q L t i - reverseRaw q L t h := by
      rw [reverse_four hz hp e htu htw huw,reverse_four hz hp e htu htw huw]
      ring
    _ = _ := by rw [hh,sub_zero]

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
