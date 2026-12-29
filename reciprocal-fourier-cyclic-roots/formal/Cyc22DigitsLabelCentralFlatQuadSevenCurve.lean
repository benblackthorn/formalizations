module

public import Cyc22DigitsLabelCentralFlatQuadSevenSixth
public import Cyc22DigitsLabelCentralFlatQuadSevenCarriage
public import Cyc22DigitsLabelCentralFlatQuadSevenReserve
import Mathlib.FieldTheory.Finite.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (Sides sides cover)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Seven

namespace Sixth

variable {q : C22ProjectiveRoot} {Y T D J : Keys} {A B : Signal} {p : Masks}
  {b c : Bool} {U V : Shore}

open Unwind

variable {a d x w u v : F} {s t : Seat} {S : Finset Seat}

/-- Cubic constraint factor determined by the fifth power of the parameter. -/
abbrev cubeLimit (z : F) := (4 - 3*z^5)*z^3

/-- Constant term prescribed by the quadratic and cubic moment parameters. -/
abbrev constantAt (z v : F) := (10 + 6*z^5)*z^2 + (5 + z^5)*v^2*z^9

/-- Nonzero quadratic moment with the cubic and constant term constraints. -/
abbrev Legal (C : Triple) :=
  C.q ≠ 0 ∧ C.u^3 = cubeLimit C.q*C.u ∧ C.e = constantAt C.q C.u

/-- Moment triple scaled by powers two, three and four. -/
abbrev scaled (a : F) (C : Triple) : Triple :=
  ⟨a^2*C.q,a^3*C.u,a^4*C.e⟩

/-- Monic quartic defined by the three moment parameters. -/
abbrev polynomial (C : Triple) (z : F) :=
  z^4 - 6*C.q*z^2 - 4*C.u*z + C.e

/-- Field roots of the quartic for a given moment triple. -/
abbrev curve (C : Triple) := Finset.univ.filter fun z => polynomial C z = 0

theorem scaled_legal {C : Triple} (h : Legal C) (ha : a ≠ 0) :
    Legal (scaled a C) := by
  obtain ⟨hn,hu,he⟩ := h
  have hf : a^10 = 1 := ZMod.pow_card_sub_one_eq_one (p := 11) ha
  have hz : (a^2*C.q)^5 = C.q^5 := by rw [mul_pow,← pow_mul,hf,one_mul]
  refine ⟨mul_ne_zero (pow_ne_zero _ ha) hn,?_,?_⟩
  · change (a^3*C.u)^3 = cubeLimit (a^2*C.q)*(a^3*C.u)
    rw [mul_pow,hu]
    unfold cubeLimit
    rw [hz]
    ring
  change a^4*C.e = constantAt (a^2*C.q) (a^3*C.u)
  rw [he]
  unfold constantAt
  rw [hz]
  calc
    _ = a^4 * (10+6*C.q^5)*C.q^2 +
        a^4*(a^10)^2*(5+C.q^5)*C.u^2*C.q^9 := by rw [hf]; ring
    _ = _ := by ring

theorem scaled_curve (C : Triple) (ha : a ≠ 0) :
    curve (scaled a C) = changeKeys 0 a (curve C) := by
  ext z
  obtain ⟨v,rfl⟩ := (changeEquiv 0 ha).surjective z
  change changeKey 0 a v ∈ curve (scaled a C) ↔ changeKey 0 a v ∈ changeKeys 0 a (curve C)
  rw [change_mem 0 ha]
  have he : polynomial (scaled a C) (changeKey 0 a v) = a^4 * polynomial C v := by
    dsimp [polynomial,scaled,changeKey]
    ring
  simp only [curve,Finset.mem_filter,Finset.mem_univ,true_and,he,mul_eq_zero,
    pow_ne_zero 4 ha,false_or]

/-- Only the four existing base quartets. The full quartets are
handled by covariance, not by enumerating their 330 masks. -/
theorem anchor (i : Fin 4) :
    average (positions (cloud i)) = 0 ∧ Legal (dataAt (positions (cloud i))) ∧
      curve (dataAt (positions (cloud i))) = positions (cloud i) := by
  fin_cases i <;> refine ⟨?_,?_,?_⟩ <;> decide +kernel

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
