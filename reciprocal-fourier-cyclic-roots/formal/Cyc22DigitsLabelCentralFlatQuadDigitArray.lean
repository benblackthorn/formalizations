module

public import Cyc22DigitsLabelCentralFlatQuadEdgeSpecialize
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (sign scale gauss_eval)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Unwind

variable {q : C22ProjectiveRoot} {a b : CoeffRow} {n i : ℕ}

variable {x w a₀ d : F} {p : Masks} {b₀ c₀ : Bool} {y t : Quartet} {N : Keys}

/-- Integer coefficient rows indexed by field residues modulo eleven. -/
abbrev Array11 := F → CoeffRow

/-- Vanishing of the mass of every integer coefficient row. -/
abbrev zeroMass (X : Array11) := ∀ x, massAt (X x) = 0

/-- Cyclic translation of a coefficient row by subtracting an offset. -/
abbrev rolled (h : F) (v : CoeffRow) : CoeffRow := fun j => v (j-h)

/-- Sum of rows translated by the product of frequency and row index. -/
abbrev frequency (X : Array11) (s : F) : CoeffRow :=
  ∑ u : F, rolled (s*u) (X u)

theorem roll_pair {R : Type} [CommRing R] (g : F → R)
    (hg : ∀ i j, g (i+j) = g i * g j) (v : CoeffRow) (h : F) :
    pairWith g (rolled h v) = pairWith g v * g h := by
  rw [pair_eval,pair_eval,Finset.sum_mul]
  rw [← Equiv.sum_comp (changeEquiv h (by decide : (1 : F) ≠ 0))
    (fun j => (rolled h v j : R) * g j)]
  refine Finset.sum_congr rfl fun u _ => ?_
  change (v (h+1*u-h) : R) * g (h+1*u) = _
  rw [one_mul,add_sub_cancel_left,hg]
  ring

theorem frequency_mass {X : Array11} (hz : zeroMass X) (s : F) :
    massAt (frequency X s) = 0 := by
  have he (h : F) (v : CoeffRow) : massAt (rolled h v) = massAt v := by
    rw [massAt,roll_pair (fun _ : F => (1 : ℤ)) (fun _ _ => (one_mul _).symm),mul_one]
  simp only [frequency,map_sum,he,hz,Finset.sum_const_zero]

theorem frequency_price (q : C22ProjectiveRoot) (k : F) (X : Array11) (s : F) :
    priceAt q k (frequency X s) = ∑ u : F, priceAt q k (X u) * capWave q (k*(s*u)) := by
  rw [frequency,map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  exact roll_pair (fun j => capWave q (k*j)) (fun i j => by rw [mul_add,capWave_add]) _ _

end Unwind

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
