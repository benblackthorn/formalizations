module

public import Cyc22DigitsLabelCentralFlatJetDuoAxis
import Mathlib.Tactic.IntervalCases

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {x z U V g : F}

/-- Quotient of the adjusted square by twice the separation. -/
abbrev slantValue (x z g : F) := fastRatio (g^2+possible x-possible z) (2*g)

/-- A known nonzero sum and the two cubic squares
determine each cubic without dividing by either one. -/
theorem slant_force (hx : Shape x U) (hz : Shape z V) (he : U+V = g) (hg : g ≠ 0) :
    U = slantValue x z g := by
  have hd := mul_ne_zero (by decide : (2 : F) ≠ 0) hg
  apply mul_right_cancel₀ hd
  rw [slantValue,fast_right hd,← he,← possible_read hx,← possible_read hz]
  ring

/-- Listed solutions of the slanted moment equations. -/
abbrev slantRoots (x z U V : F) :=
  (x = 1 ∧ z = 9 ∧ U = -1 ∧ V = 5) ∨ (x = 9 ∧ z = 1 ∧ U = -5 ∧ V = 1)

/-- There are eleven possible first square sums. No
physical triples, sign words or masks are traversed. -/
theorem slant_roots (x : F) :
    let z := -1-x
    let g := 5*(x-z)
    let u := slantValue x z g
    g ≠ 0 → Shape x u → Shape z (g-u) → slantRoots x z u (g-u) := by
  have hl := ZMod.val_lt x
  rw [← ZMod.natCast_zmod_val x]
  generalize x.val = n at hl ⊢
  interval_cases n <;> decide

theorem slant_nondiagonal (hx : Shape x U) (hz : Shape z V)
    (hs : x+z = -1) (he : U+V = 5*(x-z)) (hg : 5*(x-z) ≠ 0) :
    slantRoots x z U V := by
  have ez : z = -1-x := eq_sub_iff_add_eq.mpr ((add_comm z x).trans hs)
  have ev : V = 5*(x-z)-U := eq_sub_iff_add_eq.mpr ((add_comm V U).trans he)
  have eu := slant_force hx hz he hg
  rw [ev,eu,ez] at hz ⊢
  rw [eu,ez] at hx
  rw [ez] at hg
  exact slant_roots x hg hx hz

theorem slant_diagonal (hs : x+z = -1) (he : U+V = 5*(x-z)) (hg : 5*(x-z) = 0) :
    x = 5 ∧ z = 5 ∧ V = -U := by
  have h : x = z := sub_eq_zero.mp ((mul_eq_zero.mp hg).resolve_left (by decide))
  have hx : x = 5 := by
    apply mul_left_cancel₀ (by decide : (2 : F) ≠ 0)
    rw [← h] at hs
    rw [two_mul]
    rw [hs]; decide
  exact ⟨hx,h.symm.trans hx,eq_neg_of_add_eq_zero_right (he.trans hg)⟩

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
