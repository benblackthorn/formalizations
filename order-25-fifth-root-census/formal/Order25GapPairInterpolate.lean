module

public import Order25GapPairData
public import Order25LinesConfig
import Mathlib.Algebra.Field.ZMod

public section

/- The five actual F₅ coordinate functionals, with the zeroth
   coefficient (constant) treated separately from the fourth. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.Strips

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

/-- The coefficient of degree i in the indicator polynomial for the point y. -/
def weight (i y : F) : F :=
  if i = 0 then 1 - y^4 else if i = 1 then -(y^3) else
    if i = 2 then -(y^2) else if i = 3 then -y else -1

/-- Extract one coefficient of the polynomial of degree at most four interpolating f. -/
def pick (f : F → F) (i : F) : F := ∑ y, f y * weight i y

theorem evaluate_five (f : F → F) (x : F) :
    f x = pick f 0 + pick f 1*x + pick f 2*x^2 + pick f 3*x^3 + pick f 4*x^4 := by
  have delta : ∀ t y : F,
      weight 0 y + weight 1 y*t + weight 2 y*t^2 + weight 3 y*t^3 + weight 4 y*t^4 =
        if y=t then 1 else 0 := by decide
  calc
    f x = ∑ y, f y * (if y=x then (1:F) else 0) := by simp
    _ = _ := by
      simp only [pick,Finset.sum_mul,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← delta x y]
      ring

private theorem moments : ∀ i : F,
    (∑ y, weight i y) = (if i=0 then 1 else 0) ∧
    (∑ y, y * weight i y) = (if i=1 then 1 else 0) ∧
    (∑ y, y^2 * weight i y) = (if i=2 then 1 else 0) ∧
    (∑ y, y^3 * weight i y) = (if i=3 then 1 else 0) ∧
    (∑ y, y^4 * weight i y) = (if i=4 then 1 else 0) := by decide

theorem upper_three (f : F → F) (a b c d e : F)
    (h : ∀ x, f x = a + b*x + c*x^2 + d*x^3 + e*x^4) :
    pick f 2 = c ∧ pick f 3 = d ∧ pick f 4 = e := by
  have eq (i : F) : pick f i =
      a * (if i=0 then 1 else 0) + b * (if i=1 then 1 else 0) +
      c * (if i=2 then 1 else 0) + d * (if i=3 then 1 else 0) +
      e * (if i=4 then 1 else 0) := by
    obtain ⟨m₀,m₁,m₂,m₃,m₄⟩ := moments i
    simp only [pick,h,add_mul,mul_assoc,Finset.sum_add_distrib,
      ← Finset.mul_sum,m₀,m₁,m₂,m₃,m₄]
  refine ⟨?_,?_,?_⟩ <;> rw [eq] <;> simp only [ite_true, mul_one,
    ite_eq_right (by decide : (2:F) ≠ 0),ite_eq_right (by decide : (2:F) ≠ 1),
    ite_eq_right (by decide : (2:F) ≠ 3),ite_eq_right (by decide : (2:F) ≠ 4),
    ite_eq_right (by decide : (3:F) ≠ 0),ite_eq_right (by decide : (3:F) ≠ 1),
    ite_eq_right (by decide : (3:F) ≠ 2),ite_eq_right (by decide : (3:F) ≠ 4),
    ite_eq_right (by decide : (4:F) ≠ 0),ite_eq_right (by decide : (4:F) ≠ 1),
    ite_eq_right (by decide : (4:F) ≠ 2),ite_eq_right (by decide : (4:F) ≠ 3),
    mul_zero,add_zero,zero_add]

/-- This shares only the function type. The first argument remains u, the second v. -/
abbrev Sheet := LegendrePairs.Order25.Lines.Orbit.Raw

/-- Read the coefficient of uⁱ in the phase at a fixed centered fibre v. -/
@[expose]
def rowCoeff (d : Sheet) (i v : F) : F := pick (fun u => d u v) i

/-- Interpolate in both variables to recover the coefficient of uⁱvʲ. -/
@[expose]
def coeffAt (d : Sheet) (i j : F) : F := pick (rowCoeff d i) j

theorem expand_u (d : Sheet) (u v : F) :
    d u v = rowCoeff d 0 v + rowCoeff d 1 v*u + rowCoeff d 2 v*u^2 +
      rowCoeff d 3 v*u^3 + rowCoeff d 4 v*u^4 :=
  evaluate_five (fun t => d t v) u

theorem expand_v (d : Sheet) (i v : F) :
    rowCoeff d i v = coeffAt d i 0 + coeffAt d i 1*v + coeffAt d i 2*v^2 +
      coeffAt d i 3*v^3 + coeffAt d i 4*v^4 :=
  evaluate_five (rowCoeff d i) v

/-- In centered coordinates the exceptional permutation cubes its input and all others fix it. -/
@[expose]
def ray (v u : F) : F := if v=0 then u^3 else u

theorem fourth {v : F} (h : v ≠ 0) : v^4 = 1 :=
  (show ∀ t : F, t ≠ 0 → t^4 = 1 by decide) v h

theorem ray_split (f : F → F) (v u : F) :
    f v * ray v u = f v*v^4*u + (f 0 - f 0*v^4)*u^3 := by
  by_cases h : v=0
  · subst v
    simp [ray]
  · rw [ray,ite_eq_right h,fourth h]
    ring

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.Strips
end
