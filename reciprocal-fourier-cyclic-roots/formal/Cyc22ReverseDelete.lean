module

public import Cyc22ReverseSizes
import Cyc22ActualCentralResidualCorank
import Cyc22ActualPositiveTransformCRT
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Delete one actual column and transpose the remaining block, without conjugating q. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

variable {U V : Shore} {q : C22ProjectiveRoot}

private theorem rank_deleted (hp : (U,V) ∈ positiveSites q 9 10) (j : Fin 22) (hj : j ∈ V) :
    (c22OrderedFourierMinor q (V.erase j) U).rank < (V.erase j).card := by
  obtain ⟨hu,hv,_,hr⟩ := shape_and_rank hp
  let r : ↥(V.erase j) → ↥V := fun x => ⟨x.val, (Finset.mem_erase.mp x.property).2⟩
  have he : c22OrderedFourierMinor q (V.erase j) U =
      (c22OrderedFourierMinor q U V).transpose.submatrix r id := by
    ext x y
    rw [Matrix.submatrix_apply, Matrix.transpose_apply,
      c22OrderedFourierMinor_entry, c22OrderedFourierMinor_entry]
    change q.val ^ (x.val.val * y.val.val) = q.val ^ (y.val.val * x.val.val)
    rw [Nat.mul_comm]
  rw [he, Finset.card_erase_of_mem hj, hv]
  apply (Matrix.rank_submatrix_le _ _ _).trans_lt
  rw [Matrix.rank_transpose]
  omega

private theorem erase_same (V : Shore) (s : Fin 2) (x : F) :
    keys (V.erase (c22ActualSiteAtCRT s x)) s = (keys V s).erase x := by
  ext y
  rw [mem_keys, Finset.mem_erase, Finset.mem_erase, mem_keys]
  constructor
  · rintro ⟨h,hv⟩; exact ⟨fun e => h (congrArg (fun i => c22ActualSiteAtCRT s i) e),hv⟩
  rintro ⟨h,hv⟩
  refine ⟨fun e => h ?_,hv⟩
  simpa only [c22ActualSiteAtCRT_residue] using congrArg c22ActualSiteResidue e

private theorem erase_other (V : Shore) {s t : Fin 2} (hst : s ≠ t) (x : F) :
    keys (V.erase (c22ActualSiteAtCRT s x)) t = keys V t := by
  ext y
  rw [mem_keys, Finset.mem_erase, mem_keys]
  refine and_iff_right ?_
  intro e
  apply hst
  simpa only [c22ActualSiteAtCRT_parity] using congrArg c22ActualSiteParity e.symm

theorem fault_drop (hp : (U,V) ∈ positiveSites q 9 10) (hu : doubles U = 0)
    (s t : Fin 2) (hst : s ≠ t) {a b : ℕ} (hs : (keys V s).card = a+1)
    (ht : (keys V t).card = b) (hab : a+b = 9) :
    SixField.Fault (max a b) (min a b) (keys U 0) (keys U 1) := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (keys V s).card by omega)
  let j := c22ActualSiteAtCRT s x
  have hj : j ∈ V := mem_keys.mp hx
  have hw : (V.erase j).card = 9 := by
    rw [Finset.card_erase_of_mem hj, (shape_and_rank hp).2.1]
  have ha : (keys (V.erase j) s).card = a := by
    rw [erase_same V s x, Finset.card_erase_of_mem hx, hs]
    omega
  have hb : (keys (V.erase j) t).card = b := by rw [erase_other V hst x, ht]
  have hm : max a b = majority (V.erase j) := by
    rw [← key_majority, ← ha, ← hb]
    revert hst
    fin_cases s <;> fin_cases t <;> simp [max_comm]
  have hd := key_sizes U
  have hn := (shape_and_rank hp).1
  exact SixField.actual_fault (by omega) hm (by omega) (by omega) (rank_deleted hp j hj)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse

end
