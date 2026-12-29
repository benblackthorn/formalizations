module

public import Cyc22SquareSortedRank
import Mathlib.Data.Finset.Card

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

/-- Retain every doubled residue and trim the singletons until
there are d + j rows. No label is moved between parities. -/
theorem keep_doubled {U : Shore} {d : ℕ}
    (hj : doubles U ≤ d) (hd : doubles U + d ≤ U.card) :
    ∃ W ⊆ U, W.card = doubles U + d ∧ doubles W = doubles U := by
  let X := keys U 0
  let Y := keys U 1
  let k := min X.card d
  have hk : (X ∩ Y).card = doubles U := key_inter U
  have ht : X.card + Y.card = U.card := key_total U
  have hx : X ∩ Y ⊆ X := Finset.inter_subset_left
  have hy : X ∩ Y ⊆ Y := Finset.inter_subset_right
  have h₁ := Finset.card_le_card hx
  have h₂ := Finset.card_le_card hy
  have hb : (X ∩ Y).card ≤ k := by unfold k; omega
  have hc : k ≤ X.card := min_le_left _ _
  have hd' : (X ∩ Y).card ≤ doubles U + d - k := by unfold k; omega
  have he : doubles U + d - k ≤ Y.card := by unfold k; omega
  obtain ⟨A,hA,hX,ha⟩ := Finset.exists_subsuperset_card_eq hx hb hc
  obtain ⟨B,hB,hY,hb'⟩ := Finset.exists_subsuperset_card_eq hy hd' he
  obtain ⟨W,hW,h₀,h₁'⟩ := restrict_keys (U := U) hX hY
  have hAB : X ∩ Y ⊆ A ∩ B := by
    intro i hi
    exact Finset.mem_inter.mpr ⟨hA hi,hB hi⟩
  have hle := Finset.card_le_card hAB
  have hup := (doubles_bounds hW).1
  have hwb := key_inter W
  have hwa := key_total W
  rw [h₀,h₁'] at hwb hwa
  refine ⟨W,hW,?_⟩
  omega

private theorem edge_selection (q : C22ProjectiveRoot) {U V W : Shore}
    (hf : Fits (U,V)) (hw : W ⊆ U) (he : ¬ Interior (W,V)) :
    W.card ≤ (c22OrderedFourierMinor q U V).rank := by
  have hf' : Fits (W,V) := fits_below (T := (U,V)) ⟨hw,Finset.Subset.refl _⟩ hf
  exact (rank_of_edge q hf' he).ge.trans (submask_rank q hw (Finset.Subset.refl V))

theorem rank_edge_pair (q : C22ProjectiveRoot) {U V : Shore}
    (hm : U.card ≤ V.card) (hf : Fits (U,V)) (hs : Interior (U,V)) :
    majority U + doubles V ≤ (c22OrderedFourierMinor q U V).rank ∧
    doubles U + majority V ≤ (c22OrderedFourierMinor q U V).rank := by
  obtain ⟨hU,hb,hj⟩ := split_numbers U
  obtain ⟨hV,he,_⟩ := split_numbers V
  have h₁ : majority U + doubles V < U.card := hs.1
  have h₂ : doubles U + majority V < U.card := hs.2
  obtain ⟨W,hW,hc,hw⟩ := pick_sorted (U := U) (x := majority U) (y := doubles V)
    (by omega) le_rfl (by omega)
  obtain ⟨T,hT,hd,ht⟩ := keep_doubled (d := majority V) (U := U) (by omega) h₂.le
  constructor
  · rw [← hc]
    apply edge_selection q hf hW
    intro h
    have hk : majority W + doubles V < W.card := h.1
    omega
  · rw [← hd]
    apply edge_selection q hf hT
    intro h
    have hk : doubles T + majority V < T.card := h.2
    omega

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
