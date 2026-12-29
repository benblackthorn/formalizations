module

public import Cyc22BandEight64FullSignedNormalize
public import Cyc22BandEight64FullSignedAddress
import Cyc22BandEight64FullSignedRejection
import Cyc22BandEight64FullSignedAcceptance

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

open Polynomial
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

open AdjFold.Twelve
open AdjFold.Twelve.DoubleIndex (material slices by_keys fork)
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

variable {U V : Shore} {a : Fin 2}

/-- A normalized chart of the original ordered shores at one joint
address. Repeated keys are allowed between the two labelled layers. -/
structure AtAddress (L : Orders U V a) (d : K) (l : Fin 67) : Prop where
  rows : Finset.univ.image (firstSix L.x) = longSet (address l).2
  even : evenSet (scaled L d) = left (address l).1
  odd : oddSet (scaled L d) = right (address l).1

/-- No assumption on the intersection of the minority and majority
row keys: the sole numerical input from Fits is the column cap. -/
theorem joint_of_zero (L : Orders U V a) (q : C22ProjectiveRoot)
    (v2 : doubles V ≤ 2) (zero : (L.signed q).det = 0) :
    ∃ d : K, d ≠ 0 ∧ ∃ l : Fin 67, AtAddress L d l := by
  obtain ⟨k,d,hd,p,n⟩ := canonical_columns L q v2 zero
  have six : (Finset.univ.image (firstSix L.x)).card = 6 := by
    have inj : Function.Injective (firstSix L.x) := L.long_injective
    rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]
  obtain ⟨r,x⟩ := long_covers six
  have eq := compare_bank L q d hd (rowExponents r) (columns k)
    (x.symm.trans (row_read r).symm) (dyad_read r) p n
  obtain ⟨l,e⟩ := address_of_zero (unit_primitive L q d hd) k r (eq.1.mp zero)
  refine ⟨d,hd,l,?_,?_,?_⟩
  · rw [e]
    exact x.symm
  · rw [e]
    exact p
  · rw [e]
    exact n

/-- The same matrix comparison pulls the exact zero and the lower
rank bound back at q. A zero at a split place is not used here. -/
theorem joint_to_physical (L : Orders U V a) (q : C22ProjectiveRoot)
    (d : K) (hd : d ≠ 0) (l : Fin 67) (h : AtAddress L d l) :
    (L.signed q).det = 0 ∧ 7 ≤ (c22OrderedFourierMinor q U V).rank := by
  have eq := compare_bank L q d hd (A l) (B l)
    (h.rows.trans (row_read (address l).2).symm)
    (dyad_read (address l).2) h.even h.odd
  obtain ⟨zz,low⟩ := accepted (unit_primitive L q d hd) l
  refine ⟨eq.1.mpr zz,?_⟩
  rw [physical_rank L q,eq.2]
  exact low

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
