module

public import Cyc22SquareFullMotion
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

/-- A separate term, so no parity-tie hypothesis enters the orbit theorem. -/
@[expose] def tiedLoss (q : C22ProjectiveRoot) (p : Masks) : ℤ :=
  if bandMinority p.1 = bandMinority p.2 then trimmed q p else 0

private theorem visit_cases (p : Masks) (he : p.1.card = p.2.card) :
    (BandVisit p → Fits p) ∧ (BandVisit p.swap → Fits p) ∧
    (Interior p → bandMinority p.1 ≠ bandMinority p.2 →
      BandVisit p ∨ BandVisit p.swap) := by
  have hu := majority_doubles p.1
  have hv := majority_doubles p.2
  simp only [BandVisit,Fits,Interior,bandMinority,Prod.swap]
  omega

private theorem band_swap_loss (q : C22ProjectiveRoot) (p : Masks)
    (he : p.1.card = p.2.card) :
    loss q (sites p.swap) = loss q (sites p) := by
  rw [loss_sites,loss_sites]
  change (p.2.card : ℤ) - ((c22OrderedFourierMinor q p.2 p.1).rank : ℤ) = _
  rw [he,c22OrderedFourierMinor_rank_swap q p.2 p.1]

theorem band_split (q : C22ProjectiveRoot) (p : Masks) (he : p.1.card = p.2.card) :
    trimmed q p = tiedLoss q p + (bandLoss q p + bandLoss q p.swap) := by
  obtain ⟨hv,hw,ht⟩ := visit_cases p he
  have ha : BandVisit p → bandMinority p.1 < bandMinority p.2 := fun h => h.2
  have hb : BandVisit p.swap → bandMinority p.2 < bandMinority p.1 := fun h => h.2
  unfold tiedLoss bandLoss
  by_cases h : bandMinority p.1 = bandMinority p.2
  · rw [ite_eq_left h,ite_eq_right (show ¬ BandVisit p from fun x => (ha x).ne h),
      ite_eq_right (show ¬ BandVisit p.swap from fun x => (hb x).ne h.symm),add_zero,add_zero]
  rw [ite_eq_right h,zero_add]
  by_cases h₁ : BandVisit p
  · rw [ite_eq_left h₁,
      ite_eq_right (show ¬ BandVisit p.swap from fun x => (ha h₁).not_ge (hb x).le),
      add_zero,trimmed,ite_eq_left (hv h₁)]
  rw [ite_eq_right h₁,zero_add]
  by_cases h₂ : BandVisit p.swap
  · rw [ite_eq_left h₂,band_swap_loss q p he,trimmed,ite_eq_left (hw h₂)]
  rw [ite_eq_right h₂,trimmed]
  by_cases hf : Fits p
  · have hi : ¬ Interior p := fun x => (ht x h).elim h₁ h₂
    rw [ite_eq_left hf,loss_sites,rank_of_edge q hf hi,sub_self]
  · rw [ite_eq_right hf]

private theorem swap_mem {s : ℕ} {p : Masks} (hp : p ∈ shape s s) :
    p.swap ∈ shape s s :=
  mem_shape.mpr ⟨(mem_shape.mp hp).2,(mem_shape.mp hp).1⟩

theorem band_double (q : C22ProjectiveRoot) (s : ℕ) :
    (∑ p ∈ shape s s, trimmed q p) = (∑ p ∈ shape s s, tiedLoss q p) +
      2 * ∑ p ∈ shape s s, bandLoss q p := by
  have h : (∑ p ∈ shape s s, bandLoss q p) =
      ∑ p ∈ shape s s, bandLoss q p.swap := by
    exact Finset.sum_nbij' Prod.swap Prod.swap (fun _ hp => swap_mem hp)
      (fun _ hp => swap_mem hp) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  calc
    _ = ∑ p ∈ shape s s, (tiedLoss q p + (bandLoss q p + bandLoss q p.swap)) :=
      Finset.sum_congr rfl fun p hp =>
        band_split q p ((mem_shape.mp hp).1.trans (mem_shape.mp hp).2.symm)
    _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← h,two_mul]

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
