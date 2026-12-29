module

public import Cyc22PaleyBandSixUpperCut
public import Cyc22PaleyBandSixUpperWindow
public import Cyc22PaleyBandSixUpperUnit
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace BandSix

open SixField

namespace Upper

open IntegralJet

variable {M L P N : Keys}

theorem five_solitary (u : IntegralDual M) (v : IntegralDual L) (p : Window P N)
    (hm : M.card = 5) (hd : Disjoint P N) :
    (five u v P N).solitary p.select := by
  intro w h j
  have plus (x : F) (hx : x ∈ p.Z) :
      (origin u 0 * w 0) + (origin u 1 * w 1)*x + (origin u 2 * w 2)*x^2 +
        (origin u 3 * w 3)*x^3 + (origin u 4 * w 4)*x^4 = 0 := by
    obtain ⟨i,hi⟩ := p.plus hx
    have he := h i
    change (∑ j, atInt (0:F) ((five u v P N).body (p.select i) j) * w j) = 0 at he
    rw [hi,Fin.sum_univ_five] at he
    change atInt (0 : F) (row u 0 x) * w 0 + atInt (0 : F) (row u 1 x) * w 1 +
        atInt (0 : F) (row u 2 x) * w 2 + atInt (0 : F) (row u 3 x) * w 3 +
        atInt (0 : F) (row u 4 x) * w 4 = 0 at he
    rw [point u (r := 0) (by omega) (by decide),
      point u (r := 1) (by omega) (by decide),
      point u (r := 2) (by omega) (by decide),
      point u (r := 3) (by omega) (by decide),
      point u (r := 4) (by omega) (by decide)] at he
    calc
      _ = (x^0 * origin u 0) * w 0 + (x^1 * origin u 1) * w 1 +
        (x^2 * origin u 2) * w 2 + (x^3 * origin u 3) * w 3 +
        (x^4 * origin u 4) * w 4 := by ring
      _ = 0 := he
  have minus (x : F) (hx : x ∈ p.W) :
      (origin u 0 * w 0) + (origin u 1 * w 1)*x + (origin u 2 * w 2)*x^2 +
        (origin u 3 * w 3)*x^3 + (origin u 4 * w 4)*x^4 = 0 := by
    obtain ⟨i,hi⟩ := p.minus hx
    have he := h i
    change (∑ j, atInt (0:F) ((five u v P N).body (p.select i) j) * w j) = 0 at he
    rw [hi,Fin.sum_univ_five] at he
    change atInt (0 : F) (row u 0 x) * w 0 + atInt (0 : F) (row u 1 x) * w 1 +
        atInt (0 : F) (row u 2 x) * w 2 + atInt (0 : F) (row u 3 x) * w 3 +
        atInt (0 : F) (row u 4 x) * w 4 = 0 at he
    rw [point u (r := 0) (by omega) (by decide),
      point u (r := 1) (by omega) (by decide),
      point u (r := 2) (by omega) (by decide),
      point u (r := 3) (by omega) (by decide),
      point u (r := 4) (by omega) (by decide)] at he
    calc
      _ = (x^0 * origin u 0) * w 0 + (x^1 * origin u 1) * w 1 +
        (x^2 * origin u 2) * w 2 + (x^3 * origin u 3) * w 3 +
        (x^4 * origin u 4) * w 4 := by ring
      _ = 0 := he
  have hcard : (p.Z ∪ p.W).card = 5 := by
    rw [Finset.card_union_of_disjoint (Disjoint.mono p.z p.w hd),p.nz,p.nw]
  have halt := quartic_cut hcard
    (origin u 0 * w 0) (origin u 1 * w 1) (origin u 2 * w 2)
    (origin u 3 * w 3) (origin u 4 * w 4)
  obtain ⟨h0,h1,h2,h3,h4⟩ := halt (by
    intro x hx
    exact (Finset.mem_union.mp hx).elim (plus x) (minus x))
  fin_cases j
  · exact cancel (u := u) (r := 0) (by decide) h0
  · exact cancel (u := u) (r := 1) (by decide) h1
  · exact cancel (u := u) (r := 2) (by decide) h2
  · exact cancel (u := u) (r := 3) (by decide) h3
  · exact cancel (u := u) (r := 4) (by decide) h4

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
