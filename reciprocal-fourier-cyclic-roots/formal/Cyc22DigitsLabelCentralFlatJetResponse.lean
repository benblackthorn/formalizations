module

public import Cyc22DigitsLabelCentralFlatJetCenterTerms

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

/-- Six monomials in the node sum and product through weighted degree three. -/
abbrev nodeTerm (s p : F) : Six := ⟨1,s,p,s^2,s*p,s^3⟩

theorem expand_two (δ X Y s p : F) :
    8*(-δ*(1+s))^2 + (X*squareAt 0 s p + Y*squareAt 1 s p) =
      (nodeTerm s p).dot (kTwo δ X Y) := by
  simp only [squareAt,Six.dot]
  ring

theorem expand_three (δ X Y A B s p : F) :
    40*(-δ*(1+s))^3 + 15*(-δ*(1+s))*(X*squareAt 0 s p + Y*squareAt 1 s p) +
      6*(A*cubeAt 0 s p - B*cubeAt 1 s p) =
      (nodeTerm s p).dot (kThree δ X Y A B) := by
  simp only [squareAt,cubeAt,Six.dot]
  ring

variable {y t : Labels}

theorem term_zero (y t : Labels) (a b : F) :
    test 0 y t ![0,a,b] ![1,a,b] = (terms a b).dot kZero := by
  change 1 = _
  simp [Six.dot]

theorem term_one (hy : mean y = 0) (t : Labels) (a b : F) :
    test 1 y t ![0,a,b] ![1,a,b] = (terms a b).dot (kOne (mean t)) := by
  change driftPhase y t ![0,a,b] ![1,a,b] = _
  rw [drift_term hy]
  simp only [Six.dot]
  ring

theorem term_two (hy : mean y = 0) (t : Labels) (a b : F) :
    test 2 y t ![0,a,b] ![1,a,b] = (terms a b).dot (kTwo (mean t) (sqr y) (sqr t)) := by
  change 8*(driftPhase y t ![0,a,b] ![1,a,b])^2 + quadratic y t ![0,a,b] ![1,a,b] = _
  rw [drift_term hy,quadratic,square_formula,square_formula]
  exact expand_two _ _ _ _ _

theorem term_three (hy : mean y = 0) (t : Labels) (a b : F) :
    test 3 y t ![0,a,b] ![1,a,b] =
      (terms a b).dot (kThree (mean t) (sqr y) (sqr t) (cub y) (cub t)) := by
  change 40*(driftPhase y t ![0,a,b] ![1,a,b])^3 +
      15*driftPhase y t ![0,a,b] ![1,a,b]*quadratic y t ![0,a,b] ![1,a,b] +
      6*cubic y t ![0,a,b] ![1,a,b] = _
  rw [drift_term hy,quadratic,square_formula,square_formula,cubic,cube_formula,cube_formula]
  exact expand_three _ _ _ _ _ _ _

theorem test_dot {N : Keys} (ht : Tests y t (borderRate N 0 1))
    (j : Fin 4) (k : Six) (he : ∀ a b, test j y t ![0,a,b] ![1,a,b] = (terms a b).dot k) :
    (sixOf N).dot k = 0 := by
  have hm := (six_at N (test j y t) k he).symm.trans (ht j)
  exact (mul_eq_zero.mp hm).resolve_left (by decide)

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
