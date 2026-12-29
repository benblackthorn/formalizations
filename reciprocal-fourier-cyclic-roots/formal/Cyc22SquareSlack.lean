module

public import Cyc22SquareBlocks
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SDiff

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

/-- Subset of the 22 labelled positions. -/
abbrev Shore := Finset (Fin 22)

/-- Representative of the position reduced modulo eleven. -/
@[expose] def residue (i : Fin 22) : ℕ := i.val % 11

/-- Each residue has at most the two labels r and r+11.
Counting excess over distinct residues gives its double count. -/
@[expose] def doubles (X : Shore) : ℕ := X.card - (X.image residue).card

/-- Larger count of even and odd positions in the mask. -/
@[expose] def majority (X : Shore) : ℕ :=
  max (X.filter fun i => i.val % 2 = 0).card (X.filter fun i => ¬ i.val % 2 = 0).card

/-- f=0 in the size order U.card ≤ V.card. -/
abbrev Fits (p : Masks) : Prop :=
  majority p.1 + doubles p.2 ≤ p.2.card ∧ doubles p.1 + majority p.2 ≤ p.2.card

/-- Sufficient room for every extension to a square. Equality
is allowed: this conclusion does not require strict room. -/
abbrev Slack (p : Masks) : Prop :=
  majority p.1 + doubles p.2 ≤ p.1.card ∧ doubles p.1 + majority p.2 ≤ p.1.card

theorem doubles_bounds {A B : Shore} (h : A ⊆ B) :
    doubles A ≤ doubles B ∧ doubles B + A.card ≤ doubles A + B.card := by
  have h₁ : (A.image residue).card ≤ A.card := Finset.card_image_le
  have h₂ : (B.image residue).card ≤ B.card := Finset.card_image_le
  have h₃ : (A.image residue).card ≤ (B.image residue).card :=
    Finset.card_le_card (Finset.image_subset_image h)
  have h₄ : ((B \ A).image residue).card ≤ (B \ A).card := Finset.card_image_le
  have h₅ := Finset.card_union_le (A.image residue) ((B \ A).image residue)
  rw [← Finset.image_union, Finset.union_sdiff_of_subset h] at h₅
  have h₆ := Finset.card_sdiff_add_card_eq_card h
  unfold doubles
  omega

theorem majority_bounds {A B : Shore} (h : A ⊆ B) :
    majority A ≤ majority B ∧ majority B + A.card ≤ majority A + B.card := by
  let P := fun i : Fin 22 => i.val % 2 = 0
  have h₁ := Finset.card_le_card (Finset.filter_subset_filter P h)
  have h₂ := Finset.card_le_card (Finset.filter_subset_filter (fun i => ¬ P i) h)
  have h₃ := Finset.card_filter_add_card_filter_not (s := A) P
  have h₄ := Finset.card_filter_add_card_filter_not (s := B) P
  unfold majority
  dsimp only [P] at h₁ h₂ h₃ h₄
  omega

theorem fits_below {p T : Masks} (h : Below p T) (ht : Fits T) :
    Fits p := by
  have h₁ := majority_bounds h.1
  have h₂ := doubles_bounds h.1
  have h₃ := majority_bounds h.2
  have h₄ := doubles_bounds h.2
  unfold Fits at ht ⊢
  omega

theorem fits_of_slack {p T : Masks} (h : Below p T)
    (hs : T.1.card = T.2.card) (hp : Slack p) : Fits T := by
  have h₁ := majority_bounds h.1
  have h₂ := doubles_bounds h.1
  have h₃ := majority_bounds h.2
  have h₄ := doubles_bounds h.2
  unfold Slack at hp
  unfold Fits
  omega

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
