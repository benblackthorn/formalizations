module

public import Cyc22DigitsLabelCentralFlatJetDuoPoles

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SixField
  renaming normD → poles

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace DuoPlate

variable {X Z : DuoPlate} {u v h k : F} {N : Keys} {y t : Labels}
  {q : C22ProjectiveRoot} {b c i j : Bool}

theorem split_quadratic (he : quad y t u v h k 1 = quad y t u v h k (-1)) :
    sqr y*(u+v) + sqr t*(h+k) = 0 := by
  apply mul_left_cancel₀ (by decide : (-16 : F) ≠ 0)
  calc
    _ = quad y t u v h k 1 - quad y t u v h k (-1) := by
      simp only [quad,read_plus,read_minus]
      ring
    _ = _ := by rw [he,sub_self,mul_zero]

theorem split_cubic (he : skew y t u v h k 1 = skew y t u v h k (-1)) :
    cub y*bend (u+v) (coeff u v) = cub t*bend (h+k) (coeff h k) := by
  apply mul_left_cancel₀ (by decide : (2 : F) ≠ 0)
  rw [← read_bend,← read_bend]
  apply sub_eq_zero.mp
  calc
    _ = skew y t u v h k 1 - skew y t u v h k (-1) := by unfold skew; ring
    _ = 0 := sub_eq_zero.mpr he

theorem split_live (hy : Clean y) (ht : Clean t) (m : Duo u v h k poles)
    (hz : coeff u v*coeff h k = -((u+v)*(h+k)))
    (hs : sqr y*(u+v) + sqr t*(h+k) = 0) : sqr y*(u+v) ≠ 0 := by
  intro hn
  have hu := (mul_eq_zero.mp hn).resolve_left (shape hy).1
  rw [hn,zero_add] at hs
  have hk := (mul_eq_zero.mp hs).resolve_left (shape ht).1
  obtain ⟨a,_,b,_⟩ := pole_guard m
  rw [hu] at a
  rw [hk] at b
  rw [hu,zero_mul,neg_zero] at hz
  exact mul_ne_zero a b hz

/-- The quadratic jet fixes the slopes as opposites.
After that substitution the pure squares and mixed term
leave coefficient 48, which is nonzero in F₁₁. -/
theorem hinge_identity (A B x : F) :
    hinge (A-8*x) (B+8*x) - hinge (A+8*x) (B-8*x) = 48*x*(A-B) := by
  unfold hinge
  ring

theorem split_quartic (hn : sqr y*(u+v) ≠ 0)
    (hs : sqr y*(u+v) + sqr t*(h+k) = 0)
    (he : quart y t u v h k 1 = quart y t u v h k (-1)) :
    sqr y*mid (u+v) (coeff u v) = sqr t*mid (h+k) (coeff h k) := by
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ (mul_ne_zero (by decide : (48 : F) ≠ 0) hn)
  rw [mul_zero,← hinge_identity]
  apply sub_eq_zero.mpr
  simp only [quart,read_plus,read_minus,eq_neg_of_add_eq_zero_right hs,
    mul_neg,sub_neg_eq_add,← sub_eq_add_neg] at he
  exact he

/-- Nonvanishing, separation and base conditions for a pole configuration. -/
structure PoleData (Q Z U V s r a d : F) : Prop where
  live : Q*s ≠ 0
  safe : d ≠ r ∧ d ≠ -r
  base : a*d = -(s*r)
  second : Q*s+Z*r = 0
  third : U*bend s a = V*bend r d
  fourth : Q*mid s a = Z*mid r d

theorem pole_data {z : Fin 4} (m : Duo u v h k poles) (he : (core z u v h k poles).Silent) :
    PoleData (sqr (firstRow z)) (sqr (lastRow z)) (cub (firstRow z)) (cub (lastRow z))
      (u+v) (h+k) (coeff u v) (coeff h k) := by
  obtain ⟨hy,ht,ay,at',_⟩ := pair_rows z
  have hs := duo_tests hy ht he
  have h₀ := (lead_moment m hs).1
  have hp := pole_product h₀
  obtain ⟨a,b,c⟩ := centered_lenses ay at' m hs (duo_final hy ht he)
  have h₂ := split_quadratic (pole_identity m h₀ (narrow_quad _ _ _ _ _ _ _) a)
  have h₃ := split_cubic (pole_identity m h₀ (narrow_skew _ _ _ _ _ _ _) b)
  have hl := split_live hy ht m hp h₂
  exact ⟨hl,(pole_guard m).2.2,hp,h₂,h₃,
    split_quartic hl h₂ (pole_identity m h₀ (narrow_quart _ _ _ _ _ _ _) c)⟩

end DuoPlate

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
