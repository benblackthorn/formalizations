module

public import Cyc22SquareProfile
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

theorem ports_subset (s : ℕ) (T : Masks) : ports s T ⊆ sites T := by
  intro i hi
  rw [sites_apply]
  cases i with
  | inl i =>
      rw [c22Inl_mem_selectedTaggedLabels, Finset.mem_compl]
      exact (port_inl.mp hi).2
  | inr i =>
      rw [c22Inr_mem_selectedTaggedLabels]
      exact port_inr.mp hi

/-- Project a support onto precisely the sites whose deletion was tested. -/
@[expose] def clip (R : Labels) (B : Masks) : Masks :=
  c22LabelResidualMaskEquiv (sites B ∩ R)

/-- Reconstruct every needed support projection from losses on
single and double deletions within R. No untested site is queried. -/
@[expose] def traces (q : C22ProjectiveRoot) (E R : Labels) : Finset Masks :=
  (R.filter fun i => loss q (E.erase i) = 1).image fun i =>
    c22LabelResidualMaskEquiv (R.filter fun j => j ≠ i ∧ loss q ((E.erase i).erase j) = 0)

theorem traces_eq (q : C22ProjectiveRoot) {E R : Labels} (hR : R ⊆ E) :
    traces q E R = (supports q E R).image (clip R) := by
  rw [traces, supports, Finset.image_image]
  apply Finset.image_congr
  intro i _
  rw [Function.comp_apply, clip, sites_mask]
  apply congrArg c22LabelResidualMaskEquiv
  apply Finset.ext
  intro j
  rw [Finset.mem_filter, Finset.mem_inter, core, Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨hr,hne,hl⟩
    exact ⟨⟨⟨hne,hR hr⟩,hl⟩,hr⟩
  · rintro ⟨⟨⟨hne,_⟩,hl⟩,hr⟩
    exact ⟨hr,hne,hl⟩

/-- Distinct loss-one cores cannot merge on projection: the lost
site defining one core distinguishes it from every other core. -/
theorem clip_inj (q : C22ProjectiveRoot) (E R : Labels) :
    Set.InjOn (clip R) ↑(supports q E R) := by
  intro A hA B hB h
  obtain ⟨i,hi,h₁,he⟩ := mem_supports.mp hA
  obtain ⟨j,_,h₂,hf⟩ := mem_supports.mp hB
  have hAB : sites A ∩ R = sites B ∩ R :=
    c22LabelResidualMaskEquiv.injective h
  have hni : i ∉ sites B := by
    intro hmem
    have ha : i ∈ sites A ∩ R := by
      rw [hAB]
      exact Finset.mem_inter.mpr ⟨hmem,hi⟩
    have hc := Finset.mem_inter.mp ha
    have hu : i ∈ core q (E.erase i) := by rw [he]; exact hc.1
    exact (Finset.mem_erase.mp (core_subset q _ hu)).1 rfl
  have hBE : sites B ⊆ E.erase j := by rw [← hf]; exact core_subset q _
  have hBi : sites B ⊆ E.erase i :=
    Finset.subset_erase.mpr ⟨hBE.trans (Finset.erase_subset _ _),hni⟩
  have ha : 0 < loss q (sites A) := by rw [← he,core_one h₁]; decide
  have hb : 0 < loss q (sites B) := by rw [← hf,core_one h₂]; decide
  have hab : sites A ⊆ sites B := by rw [← he]; exact core_le_positive hBi hb
  have hba : sites B ⊆ sites A := by rw [← hf]; exact core_le_positive (hab.trans hBE) ha
  exact sites_injective (Finset.Subset.antisymm hab hba)

private theorem clipped_ways {q : C22ProjectiveRoot} {m n s : ℕ} {T B : Masks}
    (hb : n = s ∨ s = 11) (hB : B ∈ supports q (sites T) (ports s T)) :
    ways m n s (clip (ports s T) B) = ways m n s B := by
  have hsub := sites_subset.mpr (support_le hB)
  have he : sites (clip (ports s T) B) = sites B ∩ ports s T := sites_mask _
  rcases hb with hs | hs
  · have hrow : (clip (ports s T) B).1 = B.1 := by
      apply Finset.ext
      intro i
      have hiff : Sum.inr i ∈ sites (clip (ports s T) B) ↔
          Sum.inr i ∈ sites B ∩ ports s T := by rw [he]
      rw [Finset.mem_inter, port_inr, sites_apply, sites_apply,
        c22Inr_mem_selectedTaggedLabels, c22Inr_mem_selectedTaggedLabels] at hiff
      exact hiff.trans ⟨fun h => h.1,fun h => ⟨h,(support_le hB).1 h⟩⟩
    simp only [ways, hs, hrow, Nat.sub_self, Nat.choose_zero_right]
  · have hp : ports s T = sites T := by rw [ports, ite_eq_left hs]
    rw [hp] at he ⊢
    rw [Finset.inter_eq_left.mpr hsub] at he
    exact congrArg (ways m n s) (sites_injective he)

/-- Equal profile with only the required single/double data.
This includes the s<11 case where no coordinate support was computed. -/
theorem profile_eq_traces {q : C22ProjectiveRoot} {m n s : ℕ} {T : Masks}
    (hb : n = s ∨ s = 11) (hmn : m ≠ n) :
    profile q m n s T =
      ∑ B ∈ traces q (sites T) (ports s T), (ways m n s B : ℤ) := by
  rw [profile, ite_eq_right hmn, traces_eq q (ports_subset _ _),
    Finset.sum_image (clip_inj q _ _)]
  refine Finset.sum_congr rfl fun B hB => ?_
  rw [clipped_ways hb hB]

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
