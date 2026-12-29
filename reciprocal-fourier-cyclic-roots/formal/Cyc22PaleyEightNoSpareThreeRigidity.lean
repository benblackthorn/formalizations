module

public import Cyc22PaleyEightNoSpareThreeMixed

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.EightField

namespace NoSpare

open CentralFold CentralFold.TripleJets

open CentralFold.QuadJets CentralFold.QuadJets.Seven.Exterior

namespace ThreeCut

open FiveCut FourCut

open CentralFold.QuadJets.Seven.Sixth

variable {A B C D : Triple}

/-- A nonconstant second moment on the probes forces equal row moments. -/
theorem equal_squares (h : centeredRead A B C D) (d : C.q ≠ D.q) : A.q = B.q := by
  have a := h 2 (by decide)
  rw [mix2,mix2] at a
  apply mul_left_cancel₀ (mul_ne_zero (by decide : (7:F) ≠ 0) (sub_ne_zero.mpr d))
  linear_combination a

theorem equal_cubes (h : centeredRead A B C D) (a : A.u ≠ B.u) : C.u = D.u := by
  have e := h 3 (by decide)
  rw [mix3,mix3] at e
  apply mul_left_cancel₀ (mul_ne_zero (by decide : (4:F) ≠ 0) (sub_ne_zero.mpr a))
  linear_combination e

/-- The mixed term is 9−7·4. Equal third moments on their own
would not force their common value to vanish. -/
theorem zero_cubes (h : centeredRead A B C D)
    (d : C.q ≠ D.q) (a : A.u ≠ B.u) (b : A.q ≠ 0) : C.u = 0 := by
  have e := h 5 (by decide)
  rw [mix5,mix5,← equal_squares h d,← equal_cubes h a] at e
  have k : (9-7*4:F) * A.q * (A.u-B.u) * (C.q-D.q) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) b) (sub_ne_zero.mpr a))
      (sub_ne_zero.mpr d)
  apply mul_left_cancel₀ k
  linear_combination e

/-- The appended label changes the second moment over every
three-element set. This does not require a chosen ordering of it. -/
theorem varying {P : Keys} (p : P.card = 3) (m : CentralFold.TripleJets.Labels) :
    ∃ v ∈ P, ∃ w ∈ P,
      (datum (border m v)).q ≠ (datum (border m w)).q := by
  obtain ⟨k,h,e⟩ := pack_three p
  subst P
  by_contra neg
  have same (i j : Fin 3) : (datum (border m (k i))).q =
      (datum (border m (k j))).q := by
    exact Classical.byContradiction fun t => neg ⟨_,in_sites k i,_,in_sites k j,t⟩
  have slope (i j : Fin 3) (n : k i ≠ k j) :
      3*(k i + k j) - 2*center3 m = 0 := by
    have a := border_form m (k i)
    rw [same i j,border_form] at a
    apply mul_left_cancel₀ (sub_ne_zero.mpr n)
    linear_combination -a
  apply h.2.2
  apply mul_left_cancel₀ (by decide : (3:F) ≠ 0)
  linear_combination slope 0 1 h.1 - slope 0 2 h.2.1

end ThreeCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
