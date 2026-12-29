module

public import Cyc22CenteredSignals
public import Cyc22CenteredQuotient
public import Cyc22SquareKeys
public import Cyc22CapChannels
import Cyc22PaleyDependence

/-! The actual seed on the two labelled shores, with physical channel readback. -/

public section

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.EvenCenter
namespace Seed

/-- Nine reference positions on the row side. -/
@[expose] def rows : Shore := {1, 4, 6, 10, 11, 12, 16, 18, 21}
/-- Ten reference positions on the column side. -/
@[expose] def cols : Shore := {0, 2, 3, 8, 9, 11, 15, 16, 17, 18}

/-- Reference pair of centred row and column masks. -/
@[expose] def seed : Masks := (rows, cols)

/-- Literal CRT images, before any movement. -/
theorem rows_even : keys rows 0 = {1, -1, 4, -4, 5, -5} := by decide

theorem rows_odd : keys rows 1 = {1, -1, 0} := by decide

theorem cols_even : keys cols 0 = {0, 2, 5, -3, -4} := by decide

theorem cols_odd : keys cols 1 = {0, -2, -5, 3, 4} := by decide

theorem left_within (q : C22ProjectiveRoot) :
    Within (keys rows 0) (seedA (capWave q)) := by
  intro x hx
  have cover : keys rows 0 ∪ ({0, 2, -2, 3, -3} : Finset F) = Finset.univ := by
    rw [rows_even]
    decide
  have h := Finset.mem_univ x
  rw [← cover, Finset.mem_union] at h
  rcases h with h | h
  · exact h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  exfalso
  apply hx
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact first_zero _
  · exact first_two _
  · rw [first_odd, first_two, neg_zero]
  · exact first_three q
  · rw [first_odd, first_three, neg_zero]

theorem right_within (q : C22ProjectiveRoot) :
    Within (keys rows 1) (seedB (capWave q)) := by
  intro x hx
  rw [rows_odd, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
  by_contra h
  have h₁ : x ≠ 1 := fun he => h (Or.inl he)
  have h₂ : x ≠ -1 := fun he => h (Or.inr (Or.inl he))
  have h₀ : x ≠ 0 := fun he => h (Or.inr (Or.inr he))
  apply hx
  simp only [seedB, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.add_apply,
    spike, ite_eq_right h₀, ite_eq_right h₁, ite_eq_right h₂, mul_zero, add_zero, sub_zero]

theorem seed_channels (q : C22ProjectiveRoot) :
    ChannelsAt q (keys rows 0) (keys rows 1) (keys cols 0) (keys cols 1)
      (seedA (capWave q)) (seedB (capWave q)) where
  left := left_within q
  right := right_within q
  plus := by
    intro y hy
    rw [cols_even] at hy
    apply plus_zero q y
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hy
  minus := by
    intro y hy
    rw [cols_odd] at hy
    apply minus_zero q y
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl
    all_goals decide
  nontrivial := fun h => second_one q (congrFun h.2 1)

theorem seed_loss (q : C22ProjectiveRoot) : 0 < loss q (sites seed) :=
  positive_of_channels (U := rows) (V := cols) (seed_channels q)

theorem seed_centered (q : C22ProjectiveRoot) : seed ∈ centered q := by
  rw [centered, Finset.mem_filter, centered_coordinates, mem_oneSites, mem_shape]
  refine ⟨⟨?_, ?_, seed_loss q, ?_, ?_⟩, ?_⟩
  · decide
  · unfold Fits
    decide
  · decide
  · decide
  · decide

theorem block_present (q : C22ProjectiveRoot) : block seed ∈ blocks q :=
  (mem_blocks q _).mpr ⟨seed, seed_centered q, rfl⟩

/-- The remaining direction is an upper classification against one fixed, explicit seed. -/
theorem exact_iff_reached (q : C22ProjectiveRoot) :
    ((repeated q).filter fun p => doubles p.2 = 1).card = 12100 ↔
      ∀ p ∈ centered q, p ∈ block seed := by
  rw [one_orbit_iff]
  constructor
  · intro h p hp
    obtain ⟨B, hB⟩ := Finset.card_eq_one.mp h
    have e : block seed = B := by simpa only [hB, Finset.mem_singleton] using block_present q
    have hb := (mem_blocks q (block p)).mpr ⟨p, hp, rfl⟩
    rw [hB, Finset.mem_singleton] at hb
    rw [e, ← hb]
    exact (mem_block p p).mpr ⟨0, act_zero p⟩
  · intro h
    apply Finset.card_eq_one.mpr
    refine ⟨block seed, ?_⟩
    apply Finset.ext
    intro B
    rw [Finset.mem_singleton]
    constructor
    · intro hB
      obtain ⟨p, hp, rfl⟩ := (mem_blocks q B).mp hB
      exact block_of_mem (h p hp)
    · rintro rfl
      exact block_present q

end Seed
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.EvenCenter
