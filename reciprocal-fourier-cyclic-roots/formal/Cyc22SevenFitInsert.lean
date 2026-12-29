module

public import Cyc22SquareKeys
public import Cyc22SquareSlack
public import Cyc22SquareFullCounts
public import Cyc22PaleyEightFieldParent
import Cyc22ActualPositiveTransformCRT

/-!
# Inserting a single physical column preserves both fit inequalities

The key estimate is an inclusion; the new residue need not be new in both layers.
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne

open Legendre.Kary.Signed.Laurent.FourierNewton

private theorem new_keys (V : Shore) (c : Fin 22) (t : Fin 2) :
    keys (insert c V) t ⊆ insert (c22ActualSiteResidue c) (keys V t) := by
  intro x hx
  rcases Finset.mem_insert.mp (mem_keys.mp hx) with he | he
  · have h := congrArg c22ActualSiteResidue he
    rw [c22ActualSiteAtCRT_residue] at h
    exact Finset.mem_insert.mpr (.inl h)
  · exact Finset.mem_insert.mpr (.inr (mem_keys.mpr he))

private theorem new_doubles (V : Shore) (c : Fin 22) :
    doubles (insert c V) ≤ doubles V + 1 := by
  have sub : keys (insert c V) 0 ∩ keys (insert c V) 1 ⊆
      insert (c22ActualSiteResidue c) (keys V 0 ∩ keys V 1) := by
    intro x hx
    obtain ⟨h₀, h₁⟩ := Finset.mem_inter.mp hx
    rcases Finset.mem_insert.mp (new_keys V c 0 h₀) with he | h₀'
    · exact Finset.mem_insert.mpr (.inl he)
    rcases Finset.mem_insert.mp (new_keys V c 1 h₁) with he | h₁'
    · exact Finset.mem_insert.mpr (.inl he)
    exact Finset.mem_insert.mpr (.inr (Finset.mem_inter.mpr ⟨h₀', h₁'⟩))
  rw [← key_inter, ← key_inter]
  exact (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)

private theorem new_majority (V : Shore) (c : Fin 22) :
    majority (insert c V) ≤ majority V + 1 := by
  have bound (t : Fin 2) : (keys (insert c V) t).card ≤ (keys V t).card + 1 :=
    (Finset.card_le_card (new_keys V c t)).trans (Finset.card_insert_le _ _)
  rw [← key_majority, ← key_majority]
  exact max_le ((bound 0).trans (Nat.add_le_add (le_max_left _ _) le_rfl))
    ((bound 1).trans (Nat.add_le_add (le_max_right _ _) le_rfl))

/-- Fits is inherited on the actual insert, with no loss or rank input. -/
theorem fits_insert (U V : Shore) (hf : Fits (U,V)) (c : Fin 22) (hc : c ∉ V) :
    Fits (U,insert c V) := by
  change majority U + doubles (insert c V) ≤ (insert c V).card ∧
    doubles U + majority (insert c V) ≤ (insert c V).card
  rw [Finset.card_insert_of_notMem hc]
  constructor
  · calc
      _ ≤ majority U + (doubles V + 1) := Nat.add_le_add le_rfl (new_doubles V c)
      _ = (majority U + doubles V) + 1 := (Nat.add_assoc _ _ _).symm
      _ ≤ _ := Nat.add_le_add hf.1 le_rfl
  · calc
      _ ≤ doubles U + (majority V + 1) := Nat.add_le_add le_rfl (new_majority V c)
      _ = (doubles U + majority V) + 1 := (Nat.add_assoc _ _ _).symm
      _ ≤ _ := Nat.add_le_add hf.2 le_rfl

/-- In the eight-by-nine child the supplied column is literally the only extra label
of the exhibited eight-by-ten mask. -/
theorem insert_deleted (q : C22ProjectiveRoot) (U V : Shore)
    (h : (U,V) ∈ positiveSites q 8 9) (c : Fin 22) (hc : c ∉ V)
    (hl : 0 < loss q (sites (U,insert c V))) :
    (U,V) ∈ EightField.deleted ∧ (U,insert c V) ∈ positiveSites q 8 10 := by
  rw [positiveSites, Finset.mem_filter] at h
  obtain ⟨hU, hV⟩ := mem_shape.mp h.1
  change U.card = 8 at hU
  change V.card = 9 at hV
  have hw : (insert c V).card = 10 := by rw [Finset.card_insert_of_notMem hc, hV]
  have hp : (U,insert c V) ∈ positiveSites q 8 10 := by
    rw [positiveSites, Finset.mem_filter]
    exact ⟨mem_shape.mpr ⟨hU, hw⟩, fits_insert U V h.2.1 c hc, hl⟩
  exact ⟨(EightField.deleted_iff q).mpr ⟨hV, insert c V, Finset.subset_insert _ _, hp⟩, hp⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne
end
