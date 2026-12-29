module

public import Cyc22PaleyBandSixUpperRecover

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace BandSix

open SixField

namespace Upper

open IntegralJet

theorem linear_cut {Z : Keys} (hz : Z.card = 2) (a b : F)
    (h : ∀ x ∈ Z, a + b*x = 0) : a = 0 ∧ b = 0 := by
  have e := recover hz (fun i => if i = 0 then a else b) (by
    intro x hx
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,
      pow_one,mul_one,ite_true,ite_eq_right (by decide : (1:ℕ) ≠ 0)]
    exact h x hx)
  exact ⟨e 0 (by decide),e 1 (by decide)⟩

theorem quadratic_cut {Z : Keys} (hz : Z.card = 3) (a b c : F)
    (h : ∀ x ∈ Z, a + b*x + c*x^2 = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  let v : ℕ → F := fun i => if i = 0 then a else if i = 1 then b else c
  have e := recover hz v (by
    intro x hx
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,
      pow_one,mul_one]
    exact h x hx)
  exact ⟨e 0 (by decide),e 1 (by decide),e 2 (by decide)⟩

theorem quartic_cut {Z : Keys} (hz : Z.card = 5) (a b c d e : F)
    (h : ∀ x ∈ Z, a + b*x + c*x^2 + d*x^3 + e*x^4 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 := by
  let v : ℕ → F := fun i => if i = 0 then a else if i = 1 then b
    else if i = 2 then c else if i = 3 then d else e
  have he := recover hz v (by
    intro x hx
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,
      pow_one,mul_one]
    exact h x hx)
  exact ⟨he 0 (by decide),he 1 (by decide),he 2 (by decide),
    he 3 (by decide),he 4 (by decide)⟩

theorem double_cut {Z W : Keys} (hz : Z.card = 3) (hw : W.card = 2) (a b c d e : F)
    (hp : ∀ x ∈ Z, a + b*x + c*x^2 + d + e*x = 0)
    (hn : ∀ x ∈ W, a + b*x + c*x^2 - d - e*x = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 := by
  obtain ⟨h₁,h₂,h₃⟩ := quadratic_cut hz (a+d) (b+e) c (by
    intro x hx
    rw [← hp x hx]
    ring)
  obtain ⟨h₄,h₅⟩ := linear_cut hw (a-d) (b-e) (by
    intro x hx
    rw [← hn x hx,h₃]
    ring)
  have pair (x y : F) (h : x+y = 0) (g : x-y = 0) : x = 0 ∧ y = 0 := by
    have he := sub_eq_zero.mp g
    rw [he,← two_mul] at h
    have hy := (mul_eq_zero.mp h).resolve_left (by decide : (2 : F) ≠ 0)
    exact ⟨he.trans hy,hy⟩
  exact ⟨(pair a d h₁ h₄).1,(pair b e h₂ h₅).1,h₃,
    (pair a d h₁ h₄).2,(pair b e h₂ h₅).2⟩

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
