module

public import Cyc22IntegralLift

/-! Four plus sites and any first two minus sites determine the six lower powers. -/

public section

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
namespace IntegralJet

theorem four_points {p : Fin 4 → F} (hi : Function.Injective p)
    {a b c d : F} (h : ∀ i, a + b * p i + c * p i ^ 2 + d * p i ^ 3 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have first (i j : Fin 4) (hij : i ≠ j) :
      b + c * (p i + p j) + d * (p i ^ 2 + p i * p j + p j ^ 2) = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (hi.ne hij))
    linear_combination h i - h j
  have second (k : Fin 4) (hk : k ≠ 0) (hk' : k ≠ 1) :
      c + d * (p 0 + p 1 + p k) = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (hi.ne hk'))
    linear_combination first k 0 hk - first 1 0 (by decide)
  have hd : d = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (hi.ne (by decide : (2 : Fin 4) ≠ 3)))
    linear_combination second 2 (by decide) (by decide) - second 3 (by decide) (by decide)
  have hc := second 2 (by decide) (by decide)
  rw [hd, zero_mul, add_zero] at hc
  have hb := first 1 0 (by decide)
  rw [hc, hd, zero_mul, zero_mul, add_zero, add_zero] at hb
  exact ⟨by simpa only [hb, hc, hd, zero_mul, add_zero] using h 0, hb, hc, hd⟩

/-- Disjoint union of four positive and four negative positions. -/
abbrev Side := Fin 4 ⊕ Fin 4

/-- Two injective lists of four sites for the signed evaluation problem. -/
structure Quad where
  /-- Four sites of the positive part of the signed frame. -/
  plus : Fin 4 → F
  /-- Four sites of the negative part of the signed frame. -/
  minus : Fin 4 → F
  pinj : Function.Injective plus
  minj : Function.Injective minus
  pnz : ∀ i, plus i ≠ 0
  mnz : ∀ i, minus i ≠ 0

/-- Residue assigned to a labelled position on either side. -/
@[expose] def Quad.site (Q : Quad) : Side → F := Sum.elim Q.plus Q.minus

/-- Sign assigned to the positive or negative group of four. -/
@[expose] def sign : Side → ℤ := Sum.elim (fun _ => 1) (fun _ => -1)

/-- Conversion of an eight-place index into one of the two sides. -/
@[expose] def sample (i : Fin 6) : Side :=
  if h : i.val < 4 then Sum.inl ⟨i.val, h⟩ else Sum.inr ⟨i.val - 4, by omega⟩

theorem on_plus (i : Fin 4) : sample ⟨i.val, by omega⟩ = Sum.inl i := by
  simp only [sample, dite_eq_left i.isLt]

/-- Cubic polynomial plus a signed affine polynomial in the evaluation variable. -/
@[expose] def form (v : Fin 6 → F) (s : Side) (z : F) : F :=
  v 0 + v 1 * z + v 2 * z ^ 2 + v 3 * z ^ 3 + (sign s : F) * (v 4 + v 5 * z)

theorem separate (Q : Quad) (v : Fin 6 → F)
    (h : ∀ i, Q.site (sample i) * form v (sample i) (Q.site (sample i)) = 0) :
    v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 0 ∧ v 4 = 0 ∧ v 5 = 0 := by
  have hp (i : Fin 4) : (v 0 + v 4) + (v 1 + v 5) * Q.plus i +
      v 2 * Q.plus i ^ 2 + v 3 * Q.plus i ^ 3 = 0 := by
    have e := h ⟨i.val, by omega⟩
    rw [on_plus] at e
    have f := (mul_eq_zero.mp e).resolve_left (Q.pnz i)
    change v 0 + v 1 * Q.plus i + v 2 * Q.plus i ^ 2 + v 3 * Q.plus i ^ 3 +
      ((1 : ℤ) : F) * (v 4 + v 5 * Q.plus i) = 0 at f
    rw [Int.cast_one] at f
    linear_combination f
  obtain ⟨ha, hb, hc, hd⟩ := four_points Q.pinj hp
  have hm (i : Fin 4) (e : Q.minus i * form v (Sum.inr i) (Q.minus i) = 0) :
      v 4 + v 5 * Q.minus i = 0 := by
    have f := (mul_eq_zero.mp e).resolve_left (Q.mnz i)
    change v 0 + v 1 * Q.minus i + v 2 * Q.minus i ^ 2 + v 3 * Q.minus i ^ 3 +
      ((-1 : ℤ) : F) * (v 4 + v 5 * Q.minus i) = 0 at f
    rw [Int.cast_neg, Int.cast_one, hc, hd] at f
    apply mul_left_cancel₀ (show (2 : F) ≠ 0 by decide)
    linear_combination ha + (Q.minus i) * hb - f
  have h₀ := hm 0 (h 4)
  have h₁ := hm 1 (h 5)
  have hv : v 5 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (Q.minj.ne (by decide : (0 : Fin 4) ≠ 1)))
    linear_combination h₀ - h₁
  rw [hv, zero_mul, add_zero] at h₀
  rw [h₀, add_zero] at ha
  rw [hv, add_zero] at hb
  exact ⟨ha, hb, hc, hd, h₀, hv⟩

end IntegralJet
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
