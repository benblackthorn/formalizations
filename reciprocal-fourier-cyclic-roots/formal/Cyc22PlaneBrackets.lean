module

public import Cyc22PlaneAlphabetLift

/-! Exact integer coordinates for the three-column determinant, before choosing any pivot. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane

/-- The zero difference, not a new alphabet element. -/
@[expose] def origin : Point := ⟨0, 0, 0⟩

/-- Difference from a chosen affine base point. -/
@[expose] def offset (x a : Point) : Point :=
  ⟨x.first - a.first, x.second - a.second, x.third - a.third⟩

/-- A normal to two integer directions. -/
@[expose] def exterior (x y : Point) : Point :=
  ⟨x.second * y.third - x.third * y.second,
   x.third * y.first - x.first * y.third,
   x.first * y.second - x.second * y.first⟩

/-- Integer evaluation of a linear form. -/
@[expose] def scalar (u x : Point) : ℤ :=
  u.first * x.first + (u.second * x.second + u.third * x.third)

/-- Oriented integer bracket, with no reduction modulo the physical prime. -/
@[expose] def bracket (x y z : Point) : ℤ := scalar (exterior x y) z

/-- The complex linear part appearing in the original affine relation. -/
@[expose] noncomputable def linearAt (r s t : ℂ) (x : Point) : ℂ :=
  r * x.first + (s * x.second + t * x.third)

theorem origin_iff (x : Point) : x = origin ↔
    x.first = 0 ∧ x.second = 0 ∧ x.third = 0 := by
  cases x
  simp [origin]

theorem offset_form (r s t : ℂ) (x a : Point) :
    linearAt r s t (offset x a) = linearAt r s t x - linearAt r s t a := by
  simp only [linearAt, offset, Int.cast_sub]
  ring

theorem scalar_form (n x : Point) :
    linearAt n.first n.second n.third x = (scalar n x : ℂ) := by
  simp only [linearAt, scalar, Int.cast_mul, Int.cast_add]

theorem exterior_reversed {x y : Point} (h : exterior x y = origin) :
    exterior y x = origin := by
  rw [origin_iff] at h ⊢
  simp only [exterior, sub_eq_zero] at h ⊢
  exact ⟨by simpa only [mul_comm] using h.1.symm,
    by simpa only [mul_comm] using h.2.1.symm,
    by simpa only [mul_comm] using h.2.2.symm⟩

theorem exterior_self (p : Point) : exterior p p = origin := by
  simp only [origin_iff, exterior]
  exact ⟨by ring, by ring, by ring⟩

theorem bracket_cycle (x y z : Point) : bracket x y z = bracket y z x := by
  simp only [bracket, scalar, exterior]
  ring

theorem bracket_turn (x y z : Point) : bracket x z y = -bracket x y z := by
  simp only [bracket, scalar, exterior]
  ring

theorem bracket_left (p q : Point) : bracket p q p = 0 := by
  simp only [bracket, scalar, exterior]
  ring

theorem bracket_right (p q : Point) : bracket p q q = 0 := by
  simp only [bracket, scalar, exterior]
  ring

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane
