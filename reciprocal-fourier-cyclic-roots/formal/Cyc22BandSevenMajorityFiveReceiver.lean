module

public import Cyc22BandSevenMajorityFivePhysical
import Cyc22SquareNullity
import Cyc22SquareIncidence
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
  renaming wave → generator

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive

open scoped BigOperators
open AdjFold.Twelve
open AdjFold.Twelve.DoubleIndex (material slices by_keys fork)
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

noncomputable section

open BandEight.NoHole64 (mount shortPair)

theorem det_iff_rank_lt (A : Matrix (Fin 7) (Fin 7) ℂ) : A.det = 0 ↔ A.rank < 7 := by
  constructor
  · intro hz
    by_contra h
    have full : A.rank = Fintype.card (Fin 7) := by
      apply le_antisymm A.rank_le_height
      exact Nat.le_of_not_gt h
    have unit : IsUnit A := Matrix.mulVec_surjective_iff_isUnit.mp
      (Matrix.mulVec_surjective_iff_rank_eq_card.mpr full)
    exact (A.isUnit_iff_isUnit_det.mp unit).ne_zero hz
  · intro drop
    by_contra nz
    rw [Matrix.rank_of_det_ne_zero nz,Fintype.card_fin] at drop
    exact lt_irrefl _ drop

/-- The *same* q and ordered support drive vanishing, rank and loss.
In particular we never infer positivity from a residue zero. -/
theorem physical_iff (q : C22ProjectiveRoot) {U V : Shore} (α β : Fin 2)
    (z u c d : K) (r : Fin 462) (b : Fin 7 → ℕ)
    (hu : U.card = 7) (hv : V.card = 7) (fit : Fits (U,V))
    (hl : keys U α = mount z u (longSet r))
    (hs : keys U (opp α) = shortPair z u)
    (hp : keys V β = mount c d (posKeys b))
    (hn : keys V (opp β) = mount c d (negKeys b)) :
    (U,V) ∈ positiveSites q 7 7 ↔
      (bank (generator q u d) (rowExponents r) b).det = 0 := by
  rw [det_iff_rank_lt,← signed_rank q α β z u c d r b hu hv hl hs hp hn]
  constructor
  · intro pos
    unfold positiveSites at pos
    obtain ⟨_,_,h⟩ := Finset.mem_filter.mp pos
    rw [loss_sites] at h
    change 0 < (U.card : ℤ) - ((c22OrderedFourierMinor q U V).rank : ℤ) at h
    omega
  · intro drop
    unfold positiveSites
    refine Finset.mem_filter.mpr ⟨mem_shape.mpr ⟨hu,hv⟩,fit,?_⟩
    rw [loss_sites]
    change 0 < (U.card : ℤ) - ((c22OrderedFourierMinor q U V).rank : ℤ)
    omega

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive
