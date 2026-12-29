module

public import Cyc22ReversePaleyFour

/-! One common nonzero complex witness for a repeated triple or two disjoint pairs. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Paley

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Mirror

attribute [local instance] primeFact

/-- Difference of equally weighted pulses at two sites. -/
noncomputable abbrev diffPair (a : ℂ) (x y : F) : Signal :=
  fun e => (if e=x then a else 0) - (if e=y then a else 0)

theorem diff_price (a : ℂ) (x y : F) (f : Signal) :
    price (diffPair a x y) f = a * (f x - f y) := by
  simp [price,diffPair,sub_mul,Finset.sum_sub_distrib,ite_mul,mul_sub]

theorem two_pairs (q : C22ProjectiveRoot) {k : F} {E D : Keys} (hk : k ≠ 0)
    {x y z u : F} (hx : x ∈ E) (hy : y ∈ E) (hz : z ∈ E) (hu : u ∈ E)
    (hxy : x ≠ y) (hxz : x ≠ z) (hxu : x ≠ u) (hzu : z ≠ u)
    (j : Twins D x y) (l : Twins D z u) :
    ∃ w : Signal, SignedWord q k E D w := by
  let a := anchor q k z - anchor q k u
  let b := anchor q k x - anchor q k y
  let w := fun e => diffPair a x y e - diffPair b z u e
  have hl : a ≠ 0 := sub_ne_zero.mpr fun he => hzu (anchor_injective q hk he)
  have hw : w x = a := by simp [w,diffPair,hxy,hxz,hxu]
  have hp (f : Signal) : price w f = a * (f x - f y) - b * (f z - f u) := by
    rw [← diff_price,← diff_price]
    simp only [price,w,sub_mul,Finset.sum_sub_distrib]
  refine ⟨w,?_,?_,?_,?_,?_⟩
  · intro he
    apply hl
    rw [← hw,he,Pi.zero_apply]
  · intro e he
    by_contra hc
    have h1 : e ≠ x := fun ex => hc (ex.symm ▸ hx)
    have h2 : e ≠ y := fun ex => hc (ex.symm ▸ hy)
    have h3 : e ≠ z := fun ex => hc (ex.symm ▸ hz)
    have h4 : e ≠ u := fun ex => hc (ex.symm ▸ hu)
    exact he (by simp [w,diffPair,h1,h2,h3,h4])
  · simp [hp]
  · rw [hp]
    change a*b - b*a = 0
    ring
  intro t ht
  rw [hp]
  simp [column,j t ht,l t ht]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Paley
