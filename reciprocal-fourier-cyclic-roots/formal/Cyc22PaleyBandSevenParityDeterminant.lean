module

public import Cyc22PaleyBandSevenParityCells
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace Parity

open Legendre.Kary.Signed.C22PrimeNewton (atValue)

variable {U V : Shore}
variable {K : Type*} [Field K]

/-- Reindex only one shore to form a square determinant. No column
permutation, quotient or choice of a vanishing kernel is made here. -/
@[expose] def squarePoly (e : ↥V ≃ ↥U) : Matrix (↥V) (↥V) (Polynomial ℤ) :=
  Matrix.of fun i j => cellPoly (e i).val j.val

theorem same_order (e : ↥V ≃ ↥U) (q : C22ProjectiveRoot) :
    (atValue (c22ActualCRTPrimeRoot q)).mapMatrix (squarePoly e) =
      (c22OrderedFourierMinor q U V).submatrix e (Equiv.refl _) := by
  apply Matrix.ext
  intro i j
  change atValue (c22ActualCRTPrimeRoot q) (cellPoly (e i).val j.val) =
      c22OrderedFourierMinor q U V (e i) j
  rw [at_original,c22OrderedFourierMinor_entry]

theorem det_at_original (e : ↥V ≃ ↥U) (q : C22ProjectiveRoot)
    (hr : (c22OrderedFourierMinor q U V).rank < V.card) :
    atValue (c22ActualCRTPrimeRoot q) (squarePoly e).det = 0 := by
  rw [RingHom.map_det,same_order]
  by_contra hn
  have h := Matrix.rank_of_det_ne_zero hn
  rw [Matrix.rank_submatrix,Fintype.card_coe] at h
  exact (ne_of_lt hr) h

theorem det_at_binary (e : ↥V ≃ ↥U) (q : C22ProjectiveRoot)
    (hr : (c22OrderedFourierMinor q U V).rank < V.card)
    (w : Wave K) (l : F) (hp : IsPrimitiveRoot (w.cell l) 11) :
    ((atValue (w.cell l)).mapMatrix (squarePoly e)).det = 0 := by
  rw [← RingHom.map_det]
  exact specialize_primitive (c22ActualCRTPrimeRoot_isPrimitiveRoot q)
    (det_at_original e q hr) hp

end Parity

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
