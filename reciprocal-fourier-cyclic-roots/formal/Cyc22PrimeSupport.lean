module

public import Cyc22PrimeMatrix
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Card

public section

namespace Legendre.Kary.Signed.C22PrimeNewton

open scoped BigOperators
open Legendre.Kary.Signed.C2pNewton

noncomputable section

/-- C22-only replacement, not a generic prime-power transform. -/
@[expose] def fourierEval (w : ℂ) (A : F → ℂ) (r : F) : ℂ :=
  ∑ x : F, A x * w ^ (r.val * x.val)

/-- Set of residues where the function is nonzero. -/
@[expose] def supportSites (A : F → ℂ) : Finset F := by
  classical
  exact Finset.univ.filter fun i => A i ≠ 0

theorem prime_cut_zero {w : ℂ} (hw : IsPrimitiveRoot w 11)
    (D S : Finset F) (hc : D.card = S.card) (A : F → ℂ)
    (hs : ∀ i, A i ≠ 0 → i ∈ S)
    (hz : ∀ r ∈ D, fourierEval w A r = 0) : A = 0 := by
  let y (i : ↥S) := A i.val
  have hy : (primeMatrix w D S).mulVec y = 0 := by
    funext r
    let g (x : F) := A x * w ^ (r.val.val * x.val)
    calc
      _ = ∑ i : ↥S, g i.val := by
        change (∑ i : ↥S, w ^ (r.val.val * i.val.val) * A i.val) = _
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ = ∑ i ∈ S, g i := (Finset.sum_subtype S (fun _ => Iff.rfl) g).symm
      _ = ∑ i : F, g i := by
        refine Finset.sum_subset (Finset.subset_univ S) ?_
        intro i _ hi
        have he : A i = 0 := by
          by_contra hn
          exact hi (hs i hn)
        rw [show g i = A i * w ^ (r.val.val * i.val) from rfl,he,zero_mul]
      _ = _ := hz r.val r.property
  have h : y = 0 := prime_matrix_injective hw D S hc (hy.trans (Matrix.mulVec_zero _).symm)
  funext i
  change A i = 0
  by_contra hi
  exact hi (congrFun h ⟨i,hs i hi⟩)

/-- No arbitrary support bound or unmounted source is an input. -/
theorem prime_fourier_support_bound {w : ℂ} (hw : IsPrimitiveRoot w 11)
    (A : F → ℂ) (ha : ∃ i, A i ≠ 0) :
    12 ≤ (supportSites A).card + (supportSites (fourierEval w A)).card := by
  classical
  by_contra hn
  let T := supportSites (fourierEval w A)
  have ht : (Tᶜ).card + T.card = 11 := by
    simpa only [F,ZMod.card] using Finset.card_compl_add_card T
  have hs : (supportSites A).card ≤ (Tᶜ).card := by
    unfold T at ht ⊢
    omega
  obtain ⟨D,hd,hc⟩ := Finset.exists_subset_card_eq hs
  have hz (r : F) (hr : r ∈ D) : fourierEval w A r = 0 := by
    by_contra h
    exact (Finset.mem_compl.mp (hd hr)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  have he := prime_cut_zero hw D (supportSites A) hc A
    (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩) hz
  obtain ⟨i,hi⟩ := ha
  exact hi (congrFun he i)

end

end Legendre.Kary.Signed.C22PrimeNewton
