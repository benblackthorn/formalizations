module

public import Cyc22SixColumnCoefficients
import Mathlib.FieldTheory.Finite.Basic

/-!
# Two holes and the monic signed pencil on the actual five and four sites
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixColumns

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Five and four column sites partitioning the residues outside the unit endpoints. -/
structure Grid where
  /-- Five-site layer in the normalized column grid. -/
  C : Finset F
  /-- Four-site layer in the normalized column grid. -/
  D : Finset F
  five : C.card = 5
  four : D.card = 4
  nine : (C ∪ D).card = 9
  both : ∀ x : F, x ∈ C ∪ D ↔ x ≠ 1 ∧ x ≠ -1

/-- Five lower coefficients of the monic column quintic. -/
structure Quintic where
  /-- Fourth-degree coefficient of the monic column quintic. -/
  t : F
  /-- Cubic coefficient of the monic column quintic. -/
  b : F
  /-- Quadratic coefficient of the monic column quintic. -/
  c : F
  /-- Linear coefficient of the monic column quintic. -/
  d : F
  /-- Constant coefficient of the monic column quintic. -/
  e : F

/-- Evaluation of the monic column quintic with the five lower coefficients. -/
@[expose] def Quintic.val (P : Quintic) (x : F) : F :=
  x^5 + P.t*x^4 + P.b*x^3 + P.c*x^2 + P.d*x + P.e

/-- Opposite signed affine values of the quintic on the two grid layers. -/
structure Pencil (G : Grid) (P : Quintic) (m n : F) : Prop where
  plus : ∀ x ∈ G.C, P.val x + (m*x+n) = 0
  minus : ∀ x ∈ G.D, P.val x - (m*x+n) = 0

/-- The term at degree one is not needed. -/
structure Equations (P : Quintic) (m n : F) : Prop where
  eight : 2*P.b+P.t^2 = 1
  seven : 2*P.c+2*P.t*P.b = 2*P.t
  six : 2*P.d+2*P.t*P.c+P.b^2 = 1
  five : 2*P.e+2*P.t*P.d+2*P.b*P.c = 2*P.t
  four : 2*P.t*P.e+2*P.b*P.d+P.c^2 = 1
  three : 2*P.b*P.e+2*P.c*P.d = 2*P.t
  two : 2*P.c*P.e+P.d^2-1 = m^2
  constant : P.e^2 = n^2

/-- Odd-power sum from degree one through degree nine. -/
@[expose] def carrier (x : F) : F := x^9+x^7+x^5+x^3+x

theorem Grid.carrier_zero {G : Grid} {x : F} (hx : x ∈ G.C ∪ G.D) : carrier x = 0 := by
  obtain ⟨h₁,h₂⟩ := (G.both x).mp hx
  have h : (x-1)*(x- -1)*carrier x = 0 := by
    calc
      _ = x^11-x := by unfold carrier; ring
      _ = 0 := by
        apply sub_eq_zero.mpr
        simpa only [ZMod.card] using FiniteField.pow_card x
  exact (mul_eq_zero.mp h).resolve_left
    (mul_ne_zero (sub_ne_zero.mpr h₁) (sub_ne_zero.mpr h₂))

/-- The two top powers cancel symbolically, before any root argument:
P² has the same X¹⁰ and X⁹ coefficients 1 and 2t as (X+2t)·carrier. -/
@[expose] def residual (P : Quintic) (m n : F) : List F :=
  [P.e^2-n^2, 2*P.d*P.e-2*m*n-2*P.t, 2*P.c*P.e+P.d^2-1-m^2,
   2*P.b*P.e+2*P.c*P.d-2*P.t, 2*P.t*P.e+2*P.b*P.d+P.c^2-1,
   2*P.e+2*P.t*P.d+2*P.b*P.c-2*P.t, 2*P.d+2*P.t*P.c+P.b^2-1,
   2*P.c+2*P.t*P.b-2*P.t, 2*P.b+P.t^2-1]

theorem expand_square (P : Quintic) (m n x : F) :
    atList (residual P m n) x =
      (P.val x+(m*x+n))*(P.val x-(m*x+n)) - (x+2*P.t)*carrier x := by
  simp only [residual,atList,Quintic.val,carrier]
  ring

theorem Pencil.equations {G : Grid} {P : Quintic} {m n : F} (s : Pencil G P m n) :
    Equations P m n := by
  have e : ∀ x ∈ G.C ∪ G.D, atList (residual P m n) x = 0 := by
    intro x hx
    rw [expand_square,Grid.carrier_zero hx,mul_zero,sub_zero]
    rcases Finset.mem_union.mp hx with hc | hd
    · rw [s.plus x hc,zero_mul]
    · rw [s.minus x hd,mul_zero]
  have hz := erase_coeff 9 (residual P m n) rfl G.nine.ge e
  constructor <;> apply sub_eq_zero.mp <;> apply hz <;> simp [residual]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixColumns
end
