module

public import Mathlib.Algebra.Polynomial.Roots
import Cyc22BandEight64NoHoleEqualMeanField

public section

set_option autoImplicit false

open Polynomial
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight

/-- The literal four roots on one shore divide the actual degree-five
row polynomial. The quotient has degree at most one, including the
case where the row polynomial is zero. Apply on P to G and on N to
G+D, where D comes from the two original masked slots. -/
theorem noHoleEqualMean_factor_literal_four
    (S : Finset (ZMod 11)) (G : Polynomial (ZMod 11))
    (hroots : ∀ w ∈ S, G.eval w = 0) (hG : G.natDegree ≤ 5)
    (hfour : (∏ w ∈ S, (X - C w)).natDegree = 4) :
    ∃ Q : Polynomial (ZMod 11),
      G = (∏ w ∈ S, (X - C w)) * Q ∧ Q.natDegree ≤ 1 := by
  classical
  have hd : (∏ w ∈ S, (X - C w)) ∣ G := by
    refine Finset.prod_dvd_of_coprime (fun a _ b _ h => ?_) fun a ha => ?_
    · exact pairwise_coprime_X_sub_C (s := id) Function.injective_id h
    · simpa [hroots a ha] using
        (X_sub_C_dvd_sub_C_eval (p := G) (a := a))
  obtain ⟨Q, hQ⟩ := hd
  refine ⟨Q, hQ, ?_⟩
  by_cases hz : Q = 0
  · simp [hz]
  have hn : (∏ w ∈ S, (X - C w)) ≠ 0 := by
    intro he
    simp [he] at hfour
  have hg : 4 + Q.natDegree ≤ 5 := by
    simpa only [hQ, natDegree_mul hn hz, hfour] using hG
  omega

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight
