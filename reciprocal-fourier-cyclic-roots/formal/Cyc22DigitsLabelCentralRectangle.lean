module

public import Cyc22DigitsLabelCentralGauss

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.C2pNewton
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Digits.Center

open C22Incidence
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

open scoped ComplexConjugate

theorem eliminate {A B C D u v : ℂ} (hn : ¬(u = 0 ∧ v = 0))
    (h : A*u + B*v = 0) (k : C*u + D*v = 0) : A*D = B*C := by
  by_cases hu : u = 0
  · have hv : v ≠ 0 := fun e => hn ⟨hu,e⟩
    apply mul_right_cancel₀ hv
    rw [← sub_eq_zero]
    calc
      _ = A * (C*u+D*v) - C * (A*u+B*v) := by ring
      _ = 0 := by rw [h,k,mul_zero,mul_zero,sub_self]
  · apply mul_right_cancel₀ hu
    rw [← sub_eq_zero]
    calc
      _ = D * (A*u+B*v) - B * (C*u+D*v) := by ring
      _ = 0 := by rw [h,k,mul_zero,mul_zero,sub_self]

theorem separate {s a b : ℂ} (hs : s ≠ 0) (hc : conj s = -s)
    (ha : conj a = a) (hb : conj b = b) (h : s*a = b) : a = 0 ∧ b = 0 := by
  have e := congrArg (fun z : ℂ => conj z) h
  change conj (s*a) = conj b at e
  rw [map_mul,hc,ha,hb,neg_mul,h] at e
  have hz : (2 : ℂ)*b = 0 := by
    rw [two_mul]
    exact eq_neg_iff_add_eq_zero.mp e.symm
  have h₀ := (mul_eq_zero.mp hz).resolve_left two_ne_zero
  exact ⟨(mul_eq_zero.mp (h.trans h₀)).resolve_left hs,h₀⟩

/-- Rescaled tone minus one in the two-column test. -/
abbrev entry (q : C22ProjectiveRoot) (a x y : F) := scale q a * tone x y - 1

/-- The centre contributes a genuine second frequency. Omitting
the real part would lose the additive rectangle equation. -/
theorem rectangle {q : C22ProjectiveRoot} {a x t y z : F} (ha : a ≠ 0)
    (h : entry q a x y * entry q a t z = entry q a x z * entry q a t y) :
    tone x y + tone t z = tone x z + tone t y ∧
    tone x y * tone t z = tone x z * tone t y := by
  let A := tone x y * tone t z - tone x z * tone t y
  let B := tone x y + tone t z - (tone x z + tone t y)
  have hA : conj A = A := by simp only [A,tone,map_mul,map_sub,real_sign]
  have hB : conj B = B := by simp only [B,tone,map_add,map_sub,real_sign]
  have he : scale q a * A = B := by
    apply mul_left_cancel₀ (scale_ne q ha)
    rw [← sub_eq_zero]
    calc
      _ = entry q a x y * entry q a t z - entry q a x z * entry q a t y := by
        unfold A B entry
        ring
      _ = 0 := sub_eq_zero.mpr h
  obtain ⟨hm,hs⟩ := separate (scale_ne q ha) (scale_conj q a) hA hB he
  exact ⟨sub_eq_zero.mp hs,sub_eq_zero.mp hm⟩

end C22Digits.Center

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
