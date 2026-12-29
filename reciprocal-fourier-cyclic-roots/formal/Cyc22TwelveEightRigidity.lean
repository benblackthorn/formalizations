module

public import Cyc22TwelveEightGrouped
import Cyc22TwelveCyclotomic

/-! The common complex value forces all labelled grouped masses to match over the rationals. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve.Eight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

theorem response_coefficients {q : C22ProjectiveRoot} {V : Shore} {h x y : F}
    (eq : response q V h x = response q V h y) (j : F) :
    grouped V h x j = grouped V h y j := by
  let r : F → ℚ := fun i => grouped V h x i - grouped V h y i
  have e : (∑ i : F, algebraMap ℚ ℂ (r i) * phase q i) = 0 := by
    simp only [r, map_sub, sub_mul, Finset.sum_sub_distrib, grouped_value, eq, sub_self]
  have zero : (∑ i : F, r i) = 0 := by
    simp only [r, Finset.sum_sub_distrib, grouped_total, sub_self]
  have same := Fold.constant q e
  have total : (∑ i : F, r i) = ∑ _ : F, r 10 :=
    Finset.sum_congr rfl fun i _ => same i
  rw [zero, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at total
  have last : r 10 = 0 := (mul_eq_zero.mp total.symm).resolve_left (by decide)
  exact sub_eq_zero.mp ((same j).trans last)

theorem zero_excluded {q : C22ProjectiveRoot} {V : Shore} {h y : F} (hy : y ≠ 0) :
    response q V h 0 ≠ response q V h y := by
  intro eq
  have read := response_coefficients eq (-(y * 1))
  rw [grouped_zero V h (neg_ne_zero.mpr (mul_ne_zero hy one_ne_zero)),
    grouped_at V h hy] at read
  exact shade_ne V h one_ne_zero read.symm

theorem lifted_match {q : C22ProjectiveRoot} {V : Shore} {h x y : F}
    (eq : response q V h x = response q V h y) (hx : x ≠ 0) (hy : y ≠ 0)
    {u v : F} (e : x * u = y * v) : shade V h u = shade V h v := by
  calc
    _ = grouped V h x (-(x * u)) := (grouped_at V h hx u).symm
    _ = grouped V h y (-(x * u)) := response_coefficients eq _
    _ = _ := by rw [e, grouped_at V h hy]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve.Eight
