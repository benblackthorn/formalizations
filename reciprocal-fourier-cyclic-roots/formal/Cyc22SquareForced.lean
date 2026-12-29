module

public import Cyc22SquareCharge
public import Cyc22SquareTrimming
import Mathlib.LinearAlgebra.Matrix.Rank

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

/-- In the forced part one, and only one, excess is positive.
Trim precisely that many rows to get to a full-rank boundary. -/
theorem forced_boundary {U V : Shore} (hm : U.card ≤ V.card) (hf : ¬ Fits (U,V)) :
    ∃ W ⊆ U, Fits (W,V) ∧ ¬ Interior (W,V) ∧ W.card + charge (U,V) = U.card := by
  have hu := majority_doubles U
  have hv := majority_doubles V
  have hlow : doubles V ≤ majority V := by
    have h := Finset.card_le_card
      (show keys V 0 ∩ keys V 1 ⊆ keys V 0 from Finset.inter_subset_left)
    rw [key_inter] at h
    rw [← key_majority]
    exact h.trans (le_max_left _ _)
  by_cases h : V.card < majority U + doubles V
  · obtain ⟨W,hw,hm₁,hm₂⟩ := trim_majority
      (show V.card - doubles V < majority U by omega) (by omega)
    have hk := majority_doubles W
    have hs := Finset.card_le_card hw
    refine ⟨W,hw,?_⟩
    change (majority W + doubles V ≤ V.card ∧ doubles W + majority V ≤ V.card) ∧
      ¬ (majority W + doubles V < W.card ∧ doubles W + majority V < W.card) ∧
      W.card + max (majority U + doubles V - V.card)
        (doubles U + majority V - V.card) = U.card
    omega
  · have he : V.card < doubles U + majority V := by
      by_contra hn
      exact hf ⟨le_of_not_gt h,le_of_not_gt hn⟩
    obtain ⟨W,hw,hm₁,hm₂⟩ := trim_doubles
      (show V.card - majority V ≤ doubles U by omega)
    have hk := (majority_bounds hw).1
    have hs := Finset.card_le_card hw
    refine ⟨W,hw,?_⟩
    change (majority W + doubles V ≤ V.card ∧ doubles W + majority V ≤ V.card) ∧
      ¬ (majority W + doubles V < W.card ∧ doubles W + majority V < W.card) ∧
      W.card + max (majority U + doubles V - V.card)
        (doubles U + majority V - V.card) = U.card
    omega

private theorem rows_mono (q : C22ProjectiveRoot) {W U : Shore} (V : Shore) (hw : W ⊆ U) :
    (c22OrderedFourierMinor q W V).rank ≤ (c22OrderedFourierMinor q U V).rank := by
  let inc : ↥W → ↥U := fun i => ⟨i.val,hw i.property⟩
  exact Matrix.rank_submatrix_le (c22OrderedFourierMinor q U V) inc (id : ↥V → ↥V)

theorem forced_loss (q : C22ProjectiveRoot) {p : Masks}
    (hm : p.1.card ≤ p.2.card) (hf : ¬ Fits p) :
    loss q (sites p) = (charge p : ℤ) := by
  obtain ⟨U,V⟩ := p
  apply le_antisymm _ (charge_le_loss q (U,V))
  obtain ⟨W,hw,hwf,hwe,hc⟩ := forced_boundary hm hf
  have hle := rows_mono q V hw
  rw [rank_of_edge q hwf hwe] at hle
  rw [loss_sites q (U,V)]
  dsimp only at hc hle ⊢
  omega

theorem native_split (q : C22ProjectiveRoot) {p : Masks}
    (hm : p.1.card ≤ p.2.card) :
    c22LiteralResidualSignedDeficit q p =
      (-1 : ℤ)^(p.1.card+p.2.card) * (charge p + trimmed q p) := by
  rw [deficit_sites q hm]
  by_cases hf : Fits p
  · rw [trimmed,ite_eq_left hf,charge_eq_zero.mpr hf,Nat.cast_zero,zero_add]
  · rw [trimmed,ite_eq_right hf,add_zero,forced_loss q hm hf]

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
