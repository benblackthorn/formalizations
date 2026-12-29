module

public import Cyc22SquareFullCell
public import Cyc22SquareSlack
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Union

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

/-- Representatives of full cells among masks of the specified size. -/
@[expose] def fullReps (s : ℕ) : Finset Shore := by
  classical
  exact ((Finset.univ : Shore).powersetCard s).filter fun U =>
    ∀ V ∈ fullCell U, bandWord U ≤ bandWord V

theorem full_rep {U : Shore} {s : ℕ} :
    U ∈ fullReps s ↔ U.card = s ∧ ∀ V ∈ fullCell U, bandWord U ≤ bandWord V := by
  classical
  simp only [fullReps, Finset.mem_filter, Finset.mem_powersetCard,
    Finset.subset_univ, true_and]

theorem full_cover (V : Shore) :
    ∃ U ∈ fullReps V.card, V ∈ fullCell U := by
  obtain ⟨U,hU,hmin⟩ := Finset.exists_min_image (fullCell V) bandWord ⟨V,full_self V⟩
  exact ⟨U,full_rep.mpr ⟨full_size hU,fun W hw => hmin W (full_trans hU hw)⟩,
    full_symm hU⟩

theorem full_unique {s : ℕ} {U V W : Shore} (hu : U ∈ fullReps s) (hv : V ∈ fullReps s)
    (hx : W ∈ fullCell U) (hy : W ∈ fullCell V) : U = V :=
  bandWord_injective (le_antisymm
    ((full_rep.mp hu).2 V (full_trans hx (full_symm hy)))
    ((full_rep.mp hv).2 U (full_trans hy (full_symm hx))))

/-- Pairs of full-cell representatives of equal width. -/
@[expose] def bandReps (s : ℕ) : Finset Masks := fullReps s ×ˢ fullReps s

/-- Product of the full cells of a representative pair. -/
@[expose] def bandBlock (T : Masks) : Finset Masks := fullCell T.1 ×ˢ fullCell T.2

theorem band_cover (s : ℕ) : (bandReps s).biUnion bandBlock = shape s s := by
  apply Finset.ext
  intro p
  rw [Finset.mem_biUnion,mem_shape]
  constructor
  · rintro ⟨T,hT,hp⟩
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp
      (show T ∈ fullReps s ×ˢ fullReps s from hT)
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp
      (show p ∈ fullCell T.1 ×ˢ fullCell T.2 from hp)
    exact ⟨(full_size hu).trans (full_rep.mp h₁).1,
      (full_size hv).trans (full_rep.mp h₂).1⟩
  · rintro ⟨hu,hv⟩
    obtain ⟨U,hU,h₁⟩ := full_cover p.1
    obtain ⟨V,hV,h₂⟩ := full_cover p.2
    rw [hu] at hU
    rw [hv] at hV
    exact ⟨(U,V),Finset.mem_product.mpr ⟨hU,hV⟩,Finset.mem_product.mpr ⟨h₁,h₂⟩⟩

theorem band_disjoint (s : ℕ) : Set.PairwiseDisjoint (↑(bandReps s)) bandBlock := by
  intro T hT P hP hneq
  apply Finset.disjoint_left.mpr
  intro p h₁ h₂
  change T ∈ fullReps s ×ˢ fullReps s at hT
  change P ∈ fullReps s ×ˢ fullReps s at hP
  unfold bandBlock at h₁ h₂
  obtain ⟨hu,hv⟩ := Finset.mem_product.mp hT
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hP
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp h₁
  obtain ⟨hc,hd⟩ := Finset.mem_product.mp h₂
  exact hneq (Prod.ext (full_unique hu hx ha hc) (full_unique hv hy hb hd))

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
