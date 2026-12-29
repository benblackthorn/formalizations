module

public import Cyc22SquareContacts
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

/-- At the central width we may delete either kind of tag. At other
widths the small band only deletes Fourier rows. -/
@[expose] def ports (s : ℕ) (T : Masks) : Labels :=
  if s = 11 then sites T else c22SelectedTaggedLabels ∅ T.1

theorem port_inr {s : ℕ} {T : Masks} {i : Fin 22} :
    Sum.inr i ∈ ports s T ↔ i ∈ T.1 := by
  by_cases h : s = 11
  · rw [ports, ite_eq_left h, sites_apply, c22Inr_mem_selectedTaggedLabels]
  · rw [ports, ite_eq_right h, c22Inr_mem_selectedTaggedLabels]

theorem port_inl {s : ℕ} {T : Masks} {i : Fin 22} :
    Sum.inl i ∈ ports s T ↔ s = 11 ∧ i ∉ T.2 := by
  by_cases h : s = 11
  · rw [ports, ite_eq_left h, sites_apply, c22Inl_mem_selectedTaggedLabels,
      Finset.mem_compl, and_iff_right h]
  · rw [ports, ite_eq_right h, c22Inl_mem_selectedTaggedLabels]
    simp only [Finset.notMem_empty, h, false_and]

theorem strict_child_loses_port {m n s : ℕ} {T p : Masks}
    (hT : T ∈ shape s s) (hp : p ∈ children m n T)
    (hr : m ≤ s) (hb : n = s ∨ s = 11) (hlt : m < n) :
    ∃ i ∈ ports s T, i ∉ sites p := by
  obtain ⟨h₁,h₂⟩ := mem_shape.mp hT
  obtain ⟨h₃,h₄⟩ := mem_shape.mp (mem_children.mp hp).1
  by_cases h : m < s
  · have hsub : ¬ T.1 ⊆ p.1 := by
      intro h'
      have hk := Finset.card_le_card h'
      omega
    obtain ⟨i,hi,hn⟩ := Finset.not_subset.mp hsub
    refine ⟨.inr i,port_inr.mpr hi,?_⟩
    rw [sites_apply,c22Inr_mem_selectedTaggedLabels]
    exact hn
  · have hsub : ¬ p.2 ⊆ T.2 := by
      intro h'
      have hk := Finset.card_le_card h'
      omega
    obtain ⟨i,hi,hn⟩ := Finset.not_subset.mp hsub
    refine ⟨.inl i,port_inl.mpr ⟨by omega, hn⟩,?_⟩
    rw [sites_apply,c22Inl_mem_selectedTaggedLabels,Finset.mem_compl]
    exact fun ht => ht hi

theorem children_self {s : ℕ} {T : Masks} (hT : T ∈ shape s s) :
    children s s T = {T} := by
  obtain ⟨h₁,h₂⟩ := mem_shape.mp hT
  apply Finset.ext
  intro p
  rw [mem_children,Finset.mem_singleton,mem_shape]
  constructor
  · rintro ⟨⟨hx,hy⟩,hu,hv⟩
    exact Prod.ext (Finset.eq_of_subset_of_card_le hu (by omega))
      (Finset.eq_of_subset_of_card_le hv (by omega)).symm
  · rintro rfl
    exact ⟨⟨h₁,h₂⟩,Finset.Subset.refl _,Finset.Subset.refl _⟩

/-- Canonical, rank-derived closed profile. Do not count contacts in
place of the original nullity for an empty deletion. -/
@[expose] def profile (q : C22ProjectiveRoot) (m n s : ℕ) (T : Masks) : ℤ :=
  if m = n then loss q (sites T) else
    ∑ B ∈ supports q (sites T) (ports s T), (ways m n s B : ℤ)

theorem profile_eq {q : C22ProjectiveRoot} {m n s : ℕ} {T : Masks}
    (hT : T ∈ shape s s) (hm : m ≤ s) (hn : s ≤ n) (hb : n = s ∨ s = 11)
    (hc : m < n → Caps q (sites T) (ports s T)) :
    (∑ p ∈ children m n T, loss q (sites p)) = profile q m n s T := by
  by_cases h : m = n
  · have h₁ : m = s := by omega
    have h₂ : n = s := by omega
    rw [profile, ite_eq_left h, h₁, h₂, children_self hT, Finset.sum_singleton]
  · have hlt : m < n := by omega
    rw [profile, ite_eq_right h]
    calc
      _ = ∑ p ∈ children m n T, ∑ B ∈ supports q (sites T) (ports s T),
          if Below B p then (1 : ℤ) else 0 := by
        refine Finset.sum_congr rfl fun p hp => ?_
        exact (contact (hc hlt) (sites_subset.mpr (mem_children.mp hp).2)
          (strict_child_loses_port hT hp hm hb hlt)).symm
      _ = _ := interval_count _ hm hn hT (fun _ hB => support_le hB)

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
