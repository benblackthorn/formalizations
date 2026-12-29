module

public import Cyc22EraseSplitMiddle
public import Cyc22EraseSplitSparseOne

public section

/- Translate the actual vacancy h once, using j ↦ j+h on both
   output bits. The positions of the original labels survive. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Quintic
open scoped BigOperators Classical
open Dyad
open Trace
open Quartic

variable {A : Finset G}

/-- Translation of the selected half by the negative shift. -/
@[expose] def moved (P : Finset F) (h : F) :=
  Finset.univ.filter (fun j : F => j+h ∈ P)

theorem in_moved (P : Finset F) (h j : F) : j ∈ moved P h ↔ j+h ∈ P := by
  simp [moved]

theorem moved_card (P : Finset F) (h : F) : (moved P h).card = P.card := by
  let e : ↥(moved P h) ≃ ↥P := {
    toFun := fun j => ⟨j.val+h,(in_moved P h j.val).mp j.property⟩
    invFun := fun i => ⟨i.val-h,(in_moved _ _ _).mpr (by
      rw [show (i.val:F)-h+h=i.val by ring]; exact i.property)⟩
    left_inv := fun i => Subtype.ext (show (i.val:F)+h-h=i.val by ring)
    right_inv := fun j => Subtype.ext (show (j.val:F)-h+h=j.val by ring) }
  have card := Fintype.card_congr e
  rwa [Fintype.card_coe,Fintype.card_coe] at card

theorem moved_sum (P : Finset F) (h : F) (f : F → ℂ) :
    (∑ j ∈ moved P h, f j) = ∑ i ∈ P, f (i-h) := by
  let e : F ≃ F := {
    toFun := fun j => j+h
    invFun := fun i => i-h
    left_inv := fun i => (show i+h-h=i by ring)
    right_inv := fun j => (show j-h+h=j by ring) }
  have r : Finset.univ.filter (fun i : F => i ∈ P) = P := by ext; simp
  have lhs : (∑ j ∈ moved P h, f j) =
      ∑ j : F, if j+h ∈ P then f j else 0 := by rw [← Finset.sum_filter]; rfl
  have rhs : (∑ i ∈ P, f (i-h)) =
      ∑ i : F, if i ∈ P then f (i-h) else 0 := by rw [← Finset.sum_filter,r]
  rw [lhs,rhs]
  refine Fintype.sum_equiv e _ _ ?_
  intro j
  change (if j+h ∈ P then f j else 0) = if j+h ∈ P then f (j+h-h) else 0
  rw [show j+h-h=j by ring]

theorem moved_halves (cw : (Aᶜ).card = 10) (d : Bool)
    (freq : (layer Aᶜ d).card = 5) (empty : (paired Aᶜ).card = 0)
    (h : F) (miss : h ∈ vacant A) :
    Halves (moved (layer Aᶜ d) h) (moved (layer Aᶜ (!d)) h) := by
  have card := other_bit Aᶜ d
  have part := partition A
  have zero : (shared A).card = 0 := empty
  let key : Key := h
  have hit : key ∈ vacant A := miss
  have only : vacant A = {key} := by
    have erased := Finset.card_erase_add_one hit
    have gone : (vacant A).erase key = ∅ := Finset.card_eq_zero.mp
      (by linarith only [erased,part,cw,zero])
    exact (Finset.insert_erase hit).symm.trans (by rw [gone]; rfl)
  have excluded (r : Bool) : 0 ∉ moved (layer Aᶜ r) h := by
    erw [in_moved,zero_add]
    exact output_gap r h miss
  have second : (layer Aᶜ (!d)).card = 5 := by linarith only [card,freq,cw]
  refine ⟨(moved_card (layer Aᶜ d) h).trans freq,
    (moved_card (layer Aᶜ (!d)) h).trans second,
    excluded d,excluded (!d),?_,?_⟩
  · intro j hj hj'
    have f := (in_moved _ _ _).mp hj
    have g := (in_moved _ _ _).mp hj'
    exact Finset.mem_compl.mp ((in_layer _ _ _).mp g)
      (Disjoint.other_zero (A := A) empty d (j+h) f)
  · intro j nz
    erw [in_moved,in_moved]
    by_cases f : j+h ∈ layer Aᶜ d
    · exact Or.inl f
    by_cases g : j+h ∈ layer Aᶜ (!d)
    · exact Or.inr g
    have off (r : Bool) (no : j+h ∉ layer Aᶜ r) : j+h ∈ layer A r := by
      apply (in_layer _ _ _).mpr
      by_contra bad
      exact no ((in_layer _ _ _).mpr (Finset.mem_compl.mpr bad))
    have p := off d f
    have n := off (!d) g
    have hole : j+h ∈ vacant A := by
      cases d
      · exact Finset.mem_inter.mpr ⟨p,n⟩
      · exact Finset.mem_inter.mpr ⟨n,p⟩
    erw [only,Finset.mem_singleton] at hole
    exact (nz (add_right_cancel (hole.trans (zero_add h).symm))).elim

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Quintic
end
