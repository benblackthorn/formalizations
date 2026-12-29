module

public import Cyc22DigitsLabelCentralFlatQuadSevenTrio

import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Seven

namespace Exterior

/-- Four-by-four matrix over the chosen coefficient type. -/
abbrev Grid (K : Type) := Matrix (Fin 4) (Fin 4) K

/-- Matrix with one column replaced by the matching column of a second matrix. -/
abbrev replaceCol (A D : Grid F) (j : Fin 4) :=
  A.updateCol j (fun i => D i j)

variable {P : Grid Series} {A D : Grid F}

/-- An ordinary fourfold product whose linear terms vanish. -/
theorem differential_word (h : ∀ i j, Trio (P i j) (A i j) 0 (D i j))
    (σ : Equiv.Perm (Fin 4)) :
    Trio (∏ j, P (σ j) j) (∏ j, A (σ j) j) 0
      (∑ k, ∏ j, replaceCol A D k (σ j) j) := by
  let a (j : Fin 4) := A (σ j) j
  let d (j : Fin 4) := D (σ j) j
  have hu :
      (∑ k, ∏ j, replaceCol A D k (σ j) j) =
        a 0*a 1*a 2*d 3 + (a 0*a 1*d 2+(a 0*d 1+d 0*a 1)*a 2)*a 3 := by
    simp only [Fin.sum_univ_four,Fin.prod_univ_four]
    change d 0*a 1*a 2*a 3 + a 0*d 1*a 2*a 3 +
      a 0*a 1*d 2*a 3 + a 0*a 1*a 2*d 3 = _
    ring
  rw [hu,Fin.prod_univ_four,Fin.prod_univ_four]
  exact (((h (σ 0) 0).even_mul (h (σ 1) 1)).even_mul (h (σ 2) 2)).even_mul (h (σ 3) 3)

/-- Determinant differentiation before introducing any denominator.
In particular no nonsingularity premise on A is used. -/
theorem differential (h : ∀ i j, Trio (P i j) (A i j) 0 (D i j)) :
    Trio P.det A.det 0 (∑ k, (replaceCol A D k).det) := by
  have hu :
      (∑ k, (replaceCol A D k).det) =
        ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : F) *
          (∑ k, ∏ j, replaceCol A D k (σ j) j) := by
    simp only [Matrix.det_apply',Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hu,Matrix.det_apply',Matrix.det_apply']
  have hs := Trio.sum Finset.univ _ _ _ _
    (fun σ _ => (differential_word h σ).scale (Trio.int (Equiv.Perm.sign σ : ℤ)))
  simpa only [mul_zero,Finset.sum_const_zero] using hs

end Exterior

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
