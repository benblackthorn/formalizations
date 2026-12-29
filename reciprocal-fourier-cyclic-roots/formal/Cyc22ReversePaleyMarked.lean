module

public import Cyc22ReversePaleyDeletions

/-! Two distinct marked site pairs, obtained without picking any site ordering. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Paley

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Mirror

attribute [local instance] primeFact

/-- Translated pair at offsets eight and seven times the step. -/
abbrev pairL (r d : F) : Keys := {r+d*8,r+d*7}
/-- Translated pair at offsets two and minus one times the step. -/
abbrev pairR (r d : F) : Keys := {r+d*2,r+d*(-1)}
/-- Union of the two specified translated Paley pairs. -/
abbrev marks (r d : F) : Keys := pairL r d ∪ pairR r d

theorem first_formula (m h : F) :
    m+h = m-4*h+(2*h)*8 ∧ m-h = m-4*h+(2*h)*7 := by
  have hc : (11 : F) = 0 := by decide
  constructor <;> linear_combination -h*hc

theorem second_formula (m h : F) :
    m+h = m-4*h+(8*h)*2 ∧ m-h = m-4*h+(8*h)*(-1) := by
  have hc : (11 : F) = 0 := by decide
  constructor
  · linear_combination -h*hc
  linear_combination h*hc

theorem first_twins (r : F) {d : F} (hd : d ≠ 0) :
    Twins (tri r d) (r+d*8) (r+d*7) := by
  let h := 6*d
  let m := r+4*h
  have hu : h ≠ 0 := mul_ne_zero (by decide) hd
  have he : m-4*h = r := by unfold m; ring
  have hf : 2*h = d := by
    unfold h
    rw [← mul_assoc,show (2:F)*6 = 1 by decide,one_mul]
  have hj := (twin_stencil hu _).mpr (first_inside m h)
  have hp := first_formula m h
  rw [hp.1,hp.2,he,hf] at hj
  exact hj

theorem second_twins (r : F) {d : F} (hd : d ≠ 0) :
    Twins (tri r d) (r+d*2) (r+d*(-1)) := by
  let h := 7*d
  let m := r+4*h
  have hu : h ≠ 0 := mul_ne_zero (by decide) hd
  have he : m-4*h = r := by unfold m; ring
  have hf : 8*h = d := by
    unfold h
    rw [← mul_assoc,show (8:F)*7 = 1 by decide,one_mul]
  have hj := (twin_stencil hu _).mpr (second_inside m h)
  have hp := second_formula m h
  rw [hp.1,hp.2,he,hf] at hj
  exact hj

theorem actual_pairs (r : F) {d : F} (hd : d ≠ 0) :
    Paired (marks r d) (tri r d) := by
  have hi := (chart_bijective r hd).injective
  have hn (x y : F) (h : x ≠ y) : r+d*x ≠ r+d*y := fun hj => h (hi hj)
  refine ⟨_,_,_,_,hn 8 7 (by decide),hn 2 (-1) (by decide),?_,rfl,
    first_twins r hd,second_twins r hd⟩
  apply Finset.disjoint_left.mpr
  intro x hx hy
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
  rcases hx with ha | ha <;> rcases hy with hb | hb
  · exact hn 8 2 (by decide) (ha.symm.trans hb)
  · exact hn 8 (-1) (by decide) (ha.symm.trans hb)
  · exact hn 7 2 (by decide) (ha.symm.trans hb)
  exact hn 7 (-1) (by decide) (ha.symm.trans hb)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Paley
