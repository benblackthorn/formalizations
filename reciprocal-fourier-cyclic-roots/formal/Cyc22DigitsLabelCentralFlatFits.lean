module

public import Cyc22DigitsLabelCentralFlatGrowth
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.BooleanAlgebra

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

/-- Selected Fourier rows U, selected coordinates I.
The second residual mask is their complement Iᶜ. -/
theorem selected_eq_sites (U I : Shore) :
    c22SelectedTaggedLabels I U = sites (U,Iᶜ) := by
  rw [sites_apply]
  change _ = c22SelectedTaggedLabels (Iᶜ)ᶜ U
  rw [compl_compl]

theorem selected_pressure (U I : Shore) :
    charge (U,Iᶜ) =
      max (majority U + doubles I - 11) (majority I + doubles U - 11) := by
  have h₁ := opposite_majority I
  have h₂ := opposite_doubles I
  have h₃ := shore_size I
  change max (majority U + doubles (Iᶜ) - (Iᶜ).card)
    (doubles U + majority (Iᶜ) - (Iᶜ).card) = _
  omega

private theorem selected_row (U I : Shore) (i : Fin 22) :
    c22SelectedTaggedLabels I (insert i U) =
      insert (Sum.inr i) (c22SelectedTaggedLabels I U) := by
  apply Finset.ext
  intro a
  cases a <;> simp [c22Inl_mem_selectedTaggedLabels,c22Inr_mem_selectedTaggedLabels]

private theorem selected_coord (U I : Shore) (i : Fin 22) :
    c22SelectedTaggedLabels (insert i I) U =
      insert (Sum.inl i) (c22SelectedTaggedLabels I U) := by
  apply Finset.ext
  intro a
  cases a <;> simp [c22Inl_mem_selectedTaggedLabels,c22Inr_mem_selectedTaggedLabels]

private theorem flat_pressure {q : C22ProjectiveRoot} {U I X Y : Shore}
    {i : FourierTag22}
    (hf : IsLabelRankFlat (c22PhysicalProjectiveDecone q).centralRank
      (c22SelectedTaggedLabels I U))
    (hi : i ∉ c22SelectedTaggedLabels I U)
    (he : c22SelectedTaggedLabels Y X = insert i (c22SelectedTaggedLabels I U))
    (hs : loss q (sites (U,Iᶜ)) = (charge (U,Iᶜ) : ℤ)) :
    charge (X,Yᶜ) ≤ charge (U,Iᶜ) := by
  have hstrict := hf i hi
  have h := charge_le_loss q (X,Yᶜ)
  rw [← selected_eq_sites,he,loss,Finset.card_insert_of_notMem hi] at h
  rw [← selected_eq_sites,loss] at hs
  omega

private theorem pressure_contradiction {X Y : Shore} {z : ℕ}
    (he : X.card = Y.card) (hx : X.card ≤ 11)
    (hz : 0 < z) (heq : z = majority X + doubles Y - 11)
    (hr : ∀ i ∉ X, majority (insert i X) + doubles Y - 11 ≤ z)
    (hc : ∀ i ∉ Y, majority X + doubles (insert i Y) - 11 ≤ z) :
    False := by
  rcases grow he hx with ⟨i,hi,hu⟩|⟨i,hi,hu⟩
  · have h := hr i hi
    omega
  · have h := hc i hi
    omega

/-- Flatness alone excludes the forced region on the smaller
balanced side. For an insertion only the lower bound on loss
is used, even at width eleven where the size order can flip. -/
theorem fits_of_flat {q : C22ProjectiveRoot} {U I : Shore}
    (he : U.card = I.card) (hu : U.card ≤ 11)
    (hf : IsLabelRankFlat (c22PhysicalProjectiveDecone q).centralRank
      (c22SelectedTaggedLabels I U)) :
    Fits (U,Iᶜ) := by
  by_contra hn
  have hsize := shore_size I
  have hs := forced_loss q (p := (U,Iᶜ)) (show U.card ≤ (Iᶜ).card by omega) hn
  have hz : 0 < charge (U,Iᶜ) :=
    Nat.pos_of_ne_zero (fun h => hn (charge_eq_zero.mp h))
  have hr (i : Fin 22) (hi : i ∉ U) :
      max (majority (insert i U) + doubles I - 11)
        (majority I + doubles (insert i U) - 11) ≤ charge (U,Iᶜ) := by
    rw [← selected_pressure]
    exact flat_pressure (i := .inr i) hf
      (fun h => hi ((c22Inr_mem_selectedTaggedLabels I U i).mp h))
      (selected_row U I i) hs
  have hc (i : Fin 22) (hi : i ∉ I) :
      max (majority U + doubles (insert i I) - 11)
        (majority (insert i I) + doubles U - 11) ≤ charge (U,Iᶜ) := by
    rw [← selected_pressure]
    exact flat_pressure (i := .inl i) hf
      (fun h => hi ((c22Inl_mem_selectedTaggedLabels I U i).mp h))
      (selected_coord U I i) hs
  rcases le_total (majority I + doubles U - 11) (majority U + doubles I - 11) with h|h
  · exact pressure_contradiction he hu hz ((selected_pressure U I).trans (max_eq_left h))
      (fun i hi => (le_max_left _ _).trans (hr i hi))
      (fun i hi => (le_max_left _ _).trans (hc i hi))
  · exact pressure_contradiction he.symm (by omega) hz
      ((selected_pressure U I).trans (max_eq_right h))
      (fun i hi => (le_max_right _ _).trans (hc i hi))
      (fun i hi => (le_max_right _ _).trans (hr i hi))

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
