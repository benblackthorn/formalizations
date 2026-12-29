module

public import Cyc22DigitsLabelCentralFlatQuadEdgeVolume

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

variable {y t : Quartet} {A B : Signal} {u v r d : F} {N : Keys}
  {l m : Four ℤ} {z : Four ℂ}

variable {R : Type} [CommRing R]

/-- Difference of function values at a scaled triple site and the scaled distinguished site. -/
abbrev atEdge (g : F → R) (y : Quartet) (i : Fin 3) (s : F) :=
  g (s*y.2 i) - g (s*y.1)

/-- Matrix of signed sums formed from the two sets of edge differences. -/
abbrev atCell (g : F → R) (y t : Quartet) (N : Keys) : Grid3 R := fun i j =>
  ∑ s : F, (TripleJets.ink N s : R) * (atEdge g t i (1-s) * atEdge g y j (s+1))

theorem read_cell (g : F → R) (hg : ∀ i j, g (i+j) = g i * g j)
    (y t : Quartet) (N : Keys) (i j : Fin 3) :
    pairWith g (edgeCell y t N i j) = atCell g y t N i j := by
  simp only [edgeCell,map_sum,multiple_at,character_product g hg,edgeRow,
    map_sub,pair_spot,atCell,atEdge]

theorem read_volume (g : F → R) (hg : ∀ i j, g (i+j) = g i * g j)
    (y t : Quartet) (N : Keys) :
    pairWith g (edgeVolume y t N) = volume (atCell g y t N) := by
  simp only [edgeVolume,integralVolume,tally3,map_add,map_sub,character_product g hg,
    read_cell g hg,volume,br]
  ring

/-- A single nonzero specialization disproves the claimed
complex relation. No implication from a residue zero is used. -/
theorem veto (g : F → R) (hg : ∀ i j, g (i+j) = g i * g j)
    (h : volume (atCell g y t N) ≠ 0) :
    edgeVolume y t N ≠ 0 := by
  intro hv
  apply h
  rw [← read_volume g hg,hv,map_zero]

end Unwind

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
