module

public import Cyc22L198CovectorLiftInterface

public section

namespace RF.CyclicRootRoles.At22.Overlap
open scoped BigOperators Classical
noncomputable section
variable {h : Weight} {i : G} {m : Mark}
variable {T : Type} [CommRing T]
variable {z : Pair}

/-- Polynomial evaluation at the specified boundary pair. -/
abbrev ev (p : Pair) := MvPolynomial.eval (evaluateAt p)

theorem vanishes (src : atBoundary h i m z) : special h i m ≤ RingHom.ker (ev z) :=
  fun {u} hu => src.2.2 u hu

theorem old_scalar (src : atBoundary h i m z)
    (one : localUnitLength h i m z) {f : Ambient →+* T}
    (hf : special h i m ≤ RingHom.ker f)
    (good : ∀ u, ev z u ≠ 0 → IsUnit (f u)) (u : Ambient) :
    f u = f (MvPolynomial.C (ev z u)) := by
  obtain ⟨a, ⟨s,hs,hm⟩, _⟩ := one u 1 (by rw [map_one]; exact one_ne_zero)
  have ha := src.2.2 _ hm
  rw [map_mul, map_sub, map_mul, MvPolynomial.eval_C, map_one, mul_one] at ha
  have ua : ev z u = a := sub_eq_zero.mp ((mul_eq_zero.mp ha).resolve_left hs)
  have eq : f (s * (u - MvPolynomial.C a * 1)) = 0 := hf hm
  rw [map_mul, map_sub, map_mul, map_one, mul_one] at eq
  rw [ua]
  exact sub_eq_zero.mp (remove_unit (good s hs) eq)

theorem recover (ok : special h i m ≤ RingHom.ker (ev z))
    (scalar : ∀ u, incMap ok u = incMap ok (MvPolynomial.C (ev z u))) :
    localUnitLength h i m z := by
  intro u y hy
  have ny : ev z y ≠ 0 := hy
  let a := ev z u / ev z y
  have atZero : ev z (u - MvPolynomial.C a * y) = 0 := by
    rw [map_sub, map_mul, MvPolynomial.eval_C, show a = ev z u / ev z y from rfl,
      div_mul_cancel₀ _ ny, sub_self]
  have exactZero : incMap ok (u - MvPolynomial.C a * y) = 0 := by
    rw [scalar _, atZero, map_zero, map_zero]
  obtain ⟨s,hs,hm⟩ := clear_into ok exactZero
  refine ⟨a, ⟨s, hs.ne_zero, hm⟩, ?_⟩
  rintro b ⟨l,hl,hb⟩
  have eq : ev z (l * (u - MvPolynomial.C b * y)) = 0 := ok hb
  rw [map_mul, map_sub, map_mul, MvPolynomial.eval_C] at eq
  exact (eq_div_iff ny).mpr (sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left hl)).symm

end
end RF.CyclicRootRoles.At22.Overlap
