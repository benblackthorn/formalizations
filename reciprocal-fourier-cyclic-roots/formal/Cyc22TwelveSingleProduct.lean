module

public import Cyc22TwelveSingleTau
public import Cyc22TwelveSingleFlip
public import Cyc22TwelveFoldCubic
public import Cyc22TwelveAgree
import Mathlib.Data.Finset.Card

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
noncomputable section
open scoped BigOperators

namespace SingleSeven

/-- Character digit lifted to the rational numbers. -/
@[expose] def digitQ (i : K) : ℚ := Fold.digit i

/-- Affine combination of a constant and the character scaled by its sum. -/
@[expose] def tauBlock (q : C22ProjectiveRoot) (a d : ℂ) (x : K) : ℂ :=
  d + (a*tau q)*chi x

theorem block_ne (q : C22ProjectiveRoot) {a d : ℂ}
    (ha : a = 1 ∨ a = -1) (hd : d = 1 ∨ d = -1) (x : K) :
    tauBlock q a d x ≠ 0 := by
  intro h
  have hz := separate_tau q ha hd (A:=1) (B:=digitQ x) (by
    rw [map_one,mul_one,digitQ,Fold.digit_complex]
    exact h)
  exact one_ne_zero hz.1

theorem cross_mul {A B X Y Z W : ℂ} (hn : A ≠ 0 ∨ B ≠ 0)
    (hx : A*X+B*Y = 0) (hz : A*Z+B*W = 0) : X*W = Z*Y := by
  apply sub_eq_zero.mp
  rcases hn with h | h
  · apply mul_left_cancel₀ h
    calc
      _ = (A*X+B*Y)*W - (A*Z+B*W)*Y := by ring
      _ = _ := by rw [hx,hz]; ring
  · apply mul_left_cancel₀ h
    calc
      _ = (A*Z+B*W)*X - (A*X+B*Y)*Z := by ring
      _ = _ := by rw [hx,hz]; ring

theorem compare_digits (q : C22ProjectiveRoot) {a d : ℂ}
    (ha : a = 1 ∨ a = -1) (hd : d = 1 ∨ d = -1) {x y : K}
    (h : tauBlock q a d x * tauBlock q a d (y-1) = tauBlock q a d y * tauBlock q a d (x-1)) :
    digitQ x - digitQ (x-1) = digitQ y - digitQ (y-1) ∧
    digitQ x * digitQ (y-1) = digitQ y * digitQ (x-1) := by
  have hm : a * tau q ≠ 0 := mul_ne_zero (sign_nonzero ha) (tau_ne q)
  have hh := separate_tau q ha hd
    (A := (digitQ x - digitQ (x-1)) - (digitQ y - digitQ (y-1)))
    (B := digitQ x * digitQ (y-1) - digitQ y * digitQ (x-1)) (by
      simp only [map_sub,map_mul,digitQ,Fold.digit_complex]
      apply mul_left_cancel₀ hm
      rw [mul_zero]
      calc
        _ = tauBlock q a d x * tauBlock q a d (y-1) -
            tauBlock q a d y * tauBlock q a d (x-1) := by unfold tauBlock; ring
        _ = 0 := sub_eq_zero.mpr h)
  exact ⟨sub_eq_zero.mp hh.1,sub_eq_zero.mp hh.2⟩

theorem rigid_digits {X Y Z W : ℚ} (hn : X ≠ Y) (hd : X-Y = Z-W) (hp : X*W = Z*Y) :
    Z = X ∧ W = Y := by
  have he : (X-Y)*(W-Y) = 0 := by
    calc
      _ = (X*W-Z*Y) + ((Z-W)-(X-Y))*Y := by ring
      _ = 0 := by rw [hp,hd]; ring
  have hw := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hn))
  rw [hw] at hd
  exact ⟨by simpa using congrArg (fun z : ℚ => z+Y) hd.symm,hw⟩

theorem equal_only (q : C22ProjectiveRoot) {C : Finset K} {a d A B : ℂ}
    (hC : C.card = 4) (ha : a = 1 ∨ a = -1) (hd : d = 1 ∨ d = -1)
    (hn : A ≠ 0 ∨ B ≠ 0)
    (hw : ∀ x ∈ C, A * tauBlock q a d x + B * tauBlock q a d (x-1) = 0) :
    C = agree := by
  refine Finset.eq_of_subset_of_card_le ?_ (by rw [agree_size,hC])
  intro x hx
  apply agree_mem.mpr
  apply Fold.digit_power
  change digitQ x = digitQ (x-1)
  by_contra hneq
  have same (y : K) (hy : y ∈ C) :
      y^5 = x^5 ∧ (y-1)^5 = (x-1)^5 := by
    have h := compare_digits q ha hd (cross_mul hn (hw x hx) (hw y hy))
    have hh := rigid_digits hneq h.1 h.2
    exact ⟨Fold.digit_power hh.1,Fold.digit_power hh.2⟩
  exact Fold.no_constant_pair hC (x^5) ((x-1)^5)
    (fun y hy => (same y hy).1) (fun y hy => (same y hy).2)

end SingleSeven

end
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
