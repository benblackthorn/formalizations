module

public import Cyc22DigitsLabelCentralFlatJetTag
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {a b h k : F} {i j : Fin 9}

theorem seed_center (h : F) (ha : a ≠ 0) (i : Fin 9) :
    centreKey (changeKeys h a (plainSeed i)) = h := by
  have he : ((plainSeed i).card : F) ≠ 0 := by
    rcases size_seed i with hx|hx <;> rw [hx] <;> decide
  rw [centreKey,changeKeys,Finset.card_image_of_injective _ (change_inj h ha),
    Finset.sum_image (change_inj h ha).injOn]
  simp only [changeKey,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
  rw [← Finset.mul_sum (plainSeed i) (fun x => x) a,mean_seed,mul_zero,add_zero,
    mul_comm,mul_div_cancel_right₀ _ he]

theorem split_move (h a : F) (N : Keys) :
    changeKeys h a N = (changeKeys 0 a N).image (fun x => x+h) := by
  rw [changeKeys,changeKeys,Finset.image_image]
  refine Finset.image_congr (fun x _ => ?_)
  simp only [Function.comp_apply,changeKey,zero_add]
  exact add_comm _ _

theorem offset_inj (h : F) : Function.Injective (fun x : F => x+h) :=
  fun _ _ e => add_right_cancel e

/-- Cubic zero gives a twofold slope ambiguity. Exactly one
of the two slopes is retained by requiring fifth power one. -/
theorem recover_slope (ha : a ∈ slopes i) (hb : b ∈ slopes i)
    (he : changeKeys 0 a (plainSeed i) = changeKeys 0 b (plainSeed i)) : a = b := by
  have hs (r : ℕ) : a^r * powerKey (plainSeed i) r = b^r * powerKey (plainSeed i) r := by
    rw [← scale_power _ r (slope_unit ha),he,scale_power _ r (slope_unit hb)]
  have h₂ := mul_right_cancel₀ (pivot_seed i) (hs 2)
  by_cases hz : powerKey (plainSeed i) 3 = 0
  · have hu := slope_unit ha
    rw [slopes,ite_eq_left hz,colour_mem] at ha hb
    have hh : a^5 = b^5 := ha.trans hb.symm
    apply mul_right_cancel₀ (pow_ne_zero 2 (pow_ne_zero 2 hu))
    calc
      _ = a^5 := by ring
      _ = b^5 := hh
      _ = _ := by rw [h₂]; ring
  · have h₃ := mul_right_cancel₀ hz (hs 3)
    apply mul_right_cancel₀ (pow_ne_zero 2 (slope_unit ha))
    calc
      _ = a^3 := by ring
      _ = b^3 := h₃
      _ = _ := by rw [h₂]; ring

theorem recover_plain (ha : a ∈ slopes i) (hb : b ∈ slopes j)
    (he : changeKeys h a (plainSeed i) = changeKeys k b (plainSeed j)) :
    h = k ∧ i = j ∧ a = b := by
  have ht : h = k := (seed_center h (slope_unit ha) i).symm.trans
    ((congrArg centreKey he).trans (seed_center k (slope_unit hb) j))
  subst k
  rw [split_move h a,split_move h b] at he
  have hp := Finset.image_injective (offset_inj h) he
  have hi := congrArg keyTag hp
  rw [tag_scale _ (slope_unit ha),tag_scale _ (slope_unit hb),tag_seed,tag_seed] at hi
  subst j
  exact ⟨rfl,rfl,recover_slope ha hb hp⟩

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
