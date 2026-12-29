module

public import Cyc22SquareNullity
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Erase

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

/-- A tag that cannot be dropped from a nonzero dependency. Used
as a support descriptor only when the ambient loss is one. -/
@[expose] def core (q : C22ProjectiveRoot) (E : Labels) : Labels :=
  E.filter fun i => loss q (E.erase i) = 0

theorem core_subset (q : C22ProjectiveRoot) (E : Labels) : core q E ⊆ E :=
  Finset.filter_subset _ _

theorem core_le_positive {q : C22ProjectiveRoot} {A E : Labels}
    (h : A ⊆ E) (ha : 0 < loss q A) :
    core q E ⊆ A := by
  intro i hi
  rw [core, Finset.mem_filter] at hi
  have hz := hi.2
  by_contra hn
  have hu : A ⊆ E.erase i := Finset.subset_erase.mpr ⟨h,hn⟩
  have hk := loss_mono q hu
  omega

/-- In a loss-one face, positive subfaces have a smallest member.
The intersection step uses submodularity of the original form rank. -/
theorem core_one {q : C22ProjectiveRoot} {E : Labels} (hE : loss q E = 1) :
    loss q (core q E) = 1 := by
  classical
  let P : ℕ → Prop := fun n =>
    ∃ B : Labels, B ⊆ E ∧ 0 < loss q B ∧ B.card = n
  have hex : ∃ n, P n := ⟨_,E,Finset.Subset.refl E,by omega,rfl⟩
  obtain ⟨B,hB,hpos,hcard⟩ := Nat.find_spec hex
  have hmin : ∀ A : Labels, A ⊆ E → 0 < loss q A → B ⊆ A := by
    intro A hA ha
    have h₁ := loss_mono q (Finset.union_subset hB hA)
    have h₂ := loss_supermodular q B A
    have h₃ : 0 < loss q (B ∩ A) := by omega
    have hsub : B ∩ A ⊆ E := Finset.inter_subset_left.trans hB
    have hk : Nat.find hex ≤ (B ∩ A).card :=
      Nat.find_min' hex ⟨B ∩ A,hsub,h₃,rfl⟩
    have he : B ∩ A = B :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    intro i hi
    have hi' : i ∈ B ∩ A := by rw [he]; exact hi
    exact (Finset.mem_inter.mp hi').2
  have he : core q E = B := by
    refine Finset.Subset.antisymm (core_le_positive hB hpos) ?_
    intro i hi
    refine Finset.mem_filter.mpr ⟨hB hi,?_⟩
    have hnon := loss_nonneg q (E.erase i)
    by_contra hne
    have hsmall := hmin (E.erase i) (Finset.erase_subset _ _) (by omega) hi
    exact (Finset.mem_erase.mp hsmall).1 rfl
  have hle := loss_mono q hB
  rw [he]
  omega

theorem core_inherited {q : C22ProjectiveRoot} {A E : Labels}
    (h : A ⊆ E) (ha : 0 < loss q A) (he : loss q E = 1) :
    core q A = core q E := by
  have hva : loss q A = 1 := by
    have hle := loss_mono q h
    omega
  exact Finset.Subset.antisymm
    (core_le_positive (core_le_positive h ha) (by rw [core_one he]; decide))
    (core_le_positive ((core_subset q A).trans h) (by rw [core_one hva]; decide))

/-- Use one- and two-site deletions rather than supplied projective
coordinates. The image removes duplicate descriptions of a core. -/
@[expose] def supports (q : C22ProjectiveRoot) (E R : Labels) : Finset Masks :=
  (R.filter fun i => loss q (E.erase i) = 1).image
    (fun i => c22LabelResidualMaskEquiv (core q (E.erase i)))

theorem mem_supports {q : C22ProjectiveRoot} {E R : Labels} {B : Masks} :
    B ∈ supports q E R ↔
      ∃ i ∈ R, loss q (E.erase i) = 1 ∧ core q (E.erase i) = sites B := by
  rw [supports, Finset.mem_image]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨i,(Finset.mem_filter.mp hi).1,(Finset.mem_filter.mp hi).2,(sites_mask _).symm⟩
  · rintro ⟨i,hi,h₁,h₂⟩
    refine ⟨i,Finset.mem_filter.mpr ⟨hi,h₁⟩,sites_injective ?_⟩
    rw [sites_mask,h₂]

theorem support_le {q : C22ProjectiveRoot} {T B : Masks} {R : Labels}
    (h : B ∈ supports q (sites T) R) : Below B T := by
  obtain ⟨i,_,_,hB⟩ := mem_supports.mp h
  apply sites_subset.mp
  rw [← hB]
  exact (core_subset q _).trans (Finset.erase_subset _ _)

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
