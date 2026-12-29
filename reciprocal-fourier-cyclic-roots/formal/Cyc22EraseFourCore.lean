module

public import Cyc22EraseFourCompose

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Recover
open scoped BigOperators Classical
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Frame
open Chi Sound

/-- Four central indices used for recovering templates. -/
@[expose] def core : Finset Key := {4,5,7,8}

theorem core_size : core.card = 4 := by decide

theorem eq_core : ∀ t : Key, entry t 0 = entry t 1 ↔ t ∈ core := by decide

/-- Core positions with equal character entries at zero and the given column. -/
@[expose] def coincide (z : Key) := core.filter (fun t => entry t 0 = entry t z)

theorem few : ∀ z : Key, z ≠ 0 → z ≠ 1 → (coincide z).card ≤ 2 := by decide

theorem core_read {w : MapKey} {x y : Key} (e : aff w 0 = x) (f : aff w 1 = y)
    (h : Key) : entry h x = entry h y ↔ undo w h ∈ core := by
  rw [← e, ← f, restored, eq_core]

/-- Any three distinct columns disagree somewhere among three specified rows.
H has four rows, and c need not be in H. -/
theorem variation (H : Finset Key) (c : Key) (size : H.card = 4)
    {x y z : Key} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    ∃ h ∈ H, h ≠ c ∧ ¬ (entry h x = entry h y ∧ entry h x = entry h z) := by
  obtain ⟨w, e, f⟩ := ordered_pair xy
  have n₀ : undo w z ≠ 0 := undo_ne (by rw [e]; exact Ne.symm xz)
  have n₁ : undo w z ≠ 1 := undo_ne (by rw [f]; exact Ne.symm yz)
  by_contra all
  have sub : H ⊆ insert c ((coincide (undo w z)).image (aff w)) := by
    intro h hh
    by_cases hc : h = c
    · exact Finset.mem_insert.mpr (Or.inl hc)
    have a : entry h x = entry h y ∧ entry h x = entry h z := by
      by_contra bad
      exact all ⟨h, hh, hc, bad⟩
    have b : entry (undo w h) 0 = entry (undo w h) (undo w z) := by
      rw [← restored, e, undo_apply]
      exact a.2
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr
      ⟨undo w h, Finset.mem_filter.mpr ⟨(core_read e f h).mp a.1, b⟩, undo_apply w h⟩))
  have t := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
  rw [size, Finset.card_image_of_injective _ (affine_inj w)] at t
  have no : ¬ ((4 : ℕ) ≤ 2 + 1) := by decide
  exact no (t.trans (Nat.succ_le_succ (few _ n₀ n₁)))

theorem complete_pair {H : Finset Key} {x y : Key} (size : H.card = 4)
    (rel : ∀ h ∈ H, entry h x = entry h y)
    {w : MapKey} (e : aff w 0 = x) (f : aff w 1 = y) :
    H = core.image (aff w) := by
  apply Finset.eq_of_subset_of_card_le
  · intro h hh
    exact Finset.mem_image.mpr ⟨undo w h, (core_read e f h).mp (rel h hh), undo_apply w h⟩
  · rw [Finset.card_image_of_injective _ (affine_inj w), size, core_size]

/-- If agreement is needed only away from c, exactly one row of the dyad
core is missing. The common label c is normalized to zero, not erased. -/
theorem with_hole {H : Finset Key} {c b : Key} (size : H.card = 4) (hc : c ∈ H)
    (rel : ∀ h ∈ H, h ≠ c → entry h c = entry h b)
    {w : MapKey} (e : aff w 0 = c) (f : aff w 1 = b) :
    ∃ k ∈ core, H = insert c ((core.erase k).image (aff w)) := by
  have hole : ∃ k ∈ core, aff w k ∉ H := by
    by_contra no
    have sub : core.image (aff w) ⊆ H := by
      intro t ht
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ht
      by_contra bad
      exact no ⟨k, hk, bad⟩
    have eq : core.image (aff w) = H := Finset.eq_of_subset_of_card_le sub (by
      rw [size, Finset.card_image_of_injective _ (affine_inj w), core_size])
    rw [← eq, ← e, image_at] at hc
    exact (by decide : (0 : Key) ∉ core) hc
  obtain ⟨k, hk, out⟩ := hole
  refine ⟨k, hk, Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro h hh
    by_cases same : h = c
    · exact Finset.mem_insert.mpr (Or.inl same)
    have ne : undo w h ≠ k := by
      intro bad
      have t := undo_apply w h
      rw [bad] at t
      exact out (t.symm ▸ hh)
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr
      ⟨undo w h, Finset.mem_erase.mpr ⟨ne, (core_read e f h).mp (rel h hh same)⟩, undo_apply w h⟩))
  · have hc' : ∀ t ∈ core, (core.erase t).card = 3 := by decide
    apply le_trans (Finset.card_insert_le _ _)
    rw [Finset.card_image_of_injective _ (affine_inj w), hc' k hk, size]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Recover
end
