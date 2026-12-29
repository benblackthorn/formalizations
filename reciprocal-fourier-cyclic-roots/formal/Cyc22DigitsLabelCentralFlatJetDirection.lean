module

public import Cyc22DigitsLabelCentralFlatJetCheck
import Mathlib.Tactic.IntervalCases
import Mathlib.FieldTheory.Finite.Basic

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

/-- Cubic zero distinguishes the two square classes. -/
abbrev Shape (Q H : F) : Prop :=
  Q ≠ 0 ∧ (H = 0 ↔ Q^5 = -1) ∧ (H ≠ 0 → H^2 = Q^3)

private theorem direction (r : F) :
    Clean (plane 1 r) → Shape (pw (plane 1 r) 2) (pw (plane 1 r) 3) := by
  have hl := ZMod.val_lt r
  rw [← ZMod.natCast_zmod_val r]
  generalize r.val = n at hl ⊢
  interval_cases n <;> decide

theorem Shape.scale {a Q H : F} (h : Shape Q H) (ha : a ≠ 0) :
    Shape (a^2*Q) (a^3*H) := by
  have he : (a^2)^5 = 1 := by
    rw [← pow_mul]
    exact ZMod.pow_card_sub_one_eq_one ha
  refine ⟨mul_ne_zero (pow_ne_zero 2 ha) h.1,?_,?_⟩
  · rw [mul_pow,he,one_mul,mul_eq_zero]
    exact (or_iff_right (pow_ne_zero 3 ha)).trans h.2.1
  · intro hm
    have hk : H ≠ 0 := fun e => hm (by rw [e,mul_zero])
    rw [mul_pow,h.2.2 hk]
    ring

private theorem scale_plane {a b c : F} (ha : a ≠ 0)
    (h : Shape (pw (plane b c) 2) (pw (plane b c) 3)) :
    Shape (pw (plane (a*b) (a*c)) 2) (pw (plane (a*b) (a*c)) 3) := by
  have hs (k : ℕ) : pw (plane (a*b) (a*c)) k = a^k * pw (plane b c) k := by
    change (a*b)^k + (a*c)^k + (-(a*b+a*c))^k = a^k * (b^k + c^k + (-(b+c))^k)
    rw [← mul_add a b c,← mul_neg,mul_pow,mul_pow,mul_pow]
    ring
  rw [hs,hs]
  exact Shape.scale h ha

private theorem plane_shape {a b : F} (h : Clean (plane a b)) :
    Shape (pw (plane a b) 2) (pw (plane a b) 3) := by
  by_cases ha : a = 0
  · subst a
    have hb : b ≠ 0 := Ne.symm h.1
    have hs : Shape (pw (plane 0 1) 2) (pw (plane 0 1) 3) := by decide
    simpa only [mul_zero,mul_one] using scale_plane hb hs
  let r := b/a
  have er : a*r = b := by unfold r; rw [mul_comm,div_mul_cancel₀ _ ha]
  have wk : a*(-(1+r)) = -(a+b) := by rw [mul_neg,mul_add,mul_one,er]
  have hd : Clean (plane 1 r) := by
    refine ⟨fun e => h.1 ?_,fun e => h.2.1 ?_,fun e => h.2.2 ?_⟩
    · change (1 : F) = r at e
      exact (mul_one a).symm.trans ((congrArg (a*·) e).trans er)
    · change (1 : F) = -(1+r) at e
      exact (mul_one a).symm.trans ((congrArg (a*·) e).trans wk)
    · change r = -(1+r) at e
      exact er.symm.trans ((congrArg (a*·) e).trans wk)
  simpa only [mul_one,er] using scale_plane ha (direction r hd)

theorem shape {y : Labels} (hy : Clean y) : Shape (sqr y) (cub y) := by
  have hc : Clean (centred y) := by
    simpa only [Clean,centred,ne_eq,sub_left_inj] using hy
  unfold sqr cub
  rw [plane_of_total (centre_total y)] at hc ⊢
  exact plane_shape hc

theorem opposite {y t : Labels} (hy : Clean y) (ht : Clean t)
    (hq : sqr y + sqr t = 0) (hc : cub y = 0 ↔ cub t = 0) : False := by
  have he := (shape hy).2.1.symm.trans (hc.trans (shape ht).2.1)
  have hn : sqr t = -sqr y := eq_neg_of_add_eq_zero_right hq
  rw [hn,show (-sqr y)^5 = -(sqr y)^5 by ring] at he
  rcases C22Digits.Center.marks (shape hy).1 with ⟨h,_⟩|⟨h,_⟩ <;>
    rw [h] at he <;> revert he <;> decide

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
