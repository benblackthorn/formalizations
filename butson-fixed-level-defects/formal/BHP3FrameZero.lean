module

import BHT10PrimeRows

public import BHP3FrameEncode

import Mathlib.Data.Fintype.BigOperators

public section

/- Only the double-odd Walsh column is retained at the trivial
character. Its value for every unit letter is −1. -/
namespace BHP3Rect.Paired
open Gauss Spectrum

/-- Alternating amplitudes on the four bit pairs, equal to the given scale on the diagonal. -/
@[expose] noncomputable def checker (c : ℂ) (i : Bits) : ℂ :=
  if i.1 = i.2 then c else -c

/-- Centered zero-frequency array with the prescribed checkerboard amplitude. -/
noncomputable def zeroSeed (χ : Phase ℂ) (c : ℂ) : Tape ℂ :=
  expand χ 0 (checker c)

theorem zero_entry (χ : Phase ℂ) (c : ℂ) (a : Site) :
    zeroSeed χ c a = checker c (bits a) := by
  have h : pairing 0 (coord a) = 0 := by
    change (0 : F)*(coord a).1 + 0*(coord a).2 = 0
    rw [zero_mul, zero_mul, zero_add]
  rw [zeroSeed, expand, h, neg_zero, χ.zero, one_mul]

theorem zero_injective (χ : Phase ℂ) : Function.Injective (zeroSeed χ) := by
  intro c d h
  have he := congrFun h (site (false,false) 0)
  rw [zero_entry, zero_entry, bits_site] at he
  exact he

open BHT10.Fourier renaming bit_sum → bool_pair

theorem zero_fiber (χ : Phase ℂ) (c : ℂ) : Fiber χ 0 (zeroSeed χ c) := by
  refine ⟨active_expand χ 0 (checker c),?_,?_⟩
  · rintro ⟨i,s⟩
    rw [Fintype.sum_prod_type_right]
    apply Finset.sum_eq_zero
    intro t _
    rw [bool_pair]
    cases i <;> simp [zero_entry,bits,checker]
  · rintro ⟨j,t⟩
    rw [Fintype.sum_prod_type_right]
    apply Finset.sum_eq_zero
    intro s _
    rw [bool_pair]
    cases j <;> simp [zero_entry,bits,checker]

theorem zero_action {χ : Phase ℂ} {b : ℂ} {u v : F} (hn : χ.val 1 ≠ 1)
    (hb : 10*b = 1) (hu : u*v = 1) (c : ℂ) :
    (literal χ b u).mulVec (zeroSeed χ c) = zeroSeed χ (-c) := by
  have h (i j : Bits) : block χ b u 0 i j = if opposite i j then -(5*b) else 5*b := by
    have hx : exponent 0 i j = 0 := by
      have hp (x : Plane) : pairing 0 x = 0 := by
        change (0 : F)*x.1 + 0*x.2 = 0
        rw [zero_mul,zero_mul,zero_add]
      simp [exponent,hp]
    change b * gaussian χ u 0 i j = _
    rw [evaluate χ hn hu, hx, mul_zero, χ.zero]
    cases opposite i j <;> simp <;> ring1
  rw [zeroSeed, zeroSeed, intertwine]
  apply congrArg (expand χ 0)
  funext i
  change (∑ j : Bits, block χ b u 0 i j * checker c j) = _
  rw [bits_sum]
  rcases i with ⟨p,q⟩
  cases p <;> cases q <;> simp [h,checker,opposite] <;>
    first | linear_combination c * hb | linear_combination -c * hb

end BHP3Rect.Paired
