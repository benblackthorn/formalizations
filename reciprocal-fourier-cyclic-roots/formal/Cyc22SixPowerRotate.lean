module

public import Cyc22SixPowerWindows

/-! Realize the common-window receiver by one independent physical slope. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixPower

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {U V : Shore} {β δ : Fin 2} {z l : F}

theorem rotated_window (h : β.val + δ.val = 1) (hl : l ≠ 0) (hn : V.card = 9)
    (hc : ∀ r : F, z + l*r ∈ keys V β ↔ r^5 = -1)
    (hd : ∀ r : F, z + l*r ∈ keys V δ ↔ r^5 = 1 ∧ r ≠ -2) :
    Window (keys V β) (keys V δ) (keys (rotated V z) β) (keys (rotated V z) δ)
      (z + l*(-2)) := by
  obtain ⟨h5, h4⟩ := widths h hl hn hc hd
  refine ⟨nonresidues_fixed hl hc, h5, ?_, ?_, ?_⟩
  · have h6 : z + l*(-6) ∈ keys V δ := (hd _).mpr (by decide)
    have hi : (keys V δ).erase (z + l*(-6)) ⊆ keys V δ ∩ keys (rotated V z) δ := by
      intro x hx
      obtain ⟨he, hm⟩ := Finset.mem_erase.mp hx
      refine Finset.mem_inter.mpr ⟨hm, ?_⟩
      obtain ⟨r, rfl⟩ := onto_coordinate hl z x
      exact (puncture_moved r hd).mpr ⟨((hd r).mp hm).1, fun e => he (by rw [e])⟩
    have hk := Finset.card_le_card hi
    rw [Finset.card_erase_of_mem h6, h4] at hk
    exact le_trans (by decide : 2 ≤ 4 - 1) hk
  · exact (puncture_moved (-2) hd).mpr (by decide)
  · exact fun he => ((hd _).mp he).2 rfl

theorem restore_rotated (hp : (U,V) ∈ positiveSites q 8 9)
    (hm : majority U = 6) (hu : doubles U = 2)
    (h : β.val + δ.val = 1) (hl : l ≠ 0)
    (hc : ∀ r : F, z + l*r ∈ keys V β ↔ r^5 = -1)
    (hd : ∀ r : F, z + l*r ∈ keys V δ ↔ r^5 = 1 ∧ r ≠ -2) :
    c22ActualSiteAtCRT δ (z + l*(-2)) ∉ V ∧
      (U,insert (c22ActualSiteAtCRT δ (z + l*(-2))) V) ∈ positiveSites q 8 10 := by
  obtain ⟨hshape, _, hpos⟩ := Finset.mem_filter.mp hp
  have hn : V.card = 9 := (mem_shape.mp hshape).2
  have hn' : U.card = 8 := (mem_shape.mp hshape).1
  have hv : (c22OrderedFourierMinor q U V).rank < U.card := by
    rw [loss_sites] at hpos
    change 0 < (U.card : ℤ) - ((c22OrderedFourierMinor q U V).rank : ℤ) at hpos
    omega
  have hw : (c22OrderedFourierMinor q U (rotated V z)).rank < U.card := by
    rw [rank_rotated]
    exact hv
  have win := rotated_window h hl hn hc hd
  have pair : PairOfWindows V (rotated V z) (z + l*(-2)) := by
    unfold PairOfWindows
    have he : (β = 0 ∧ δ = 1) ∨ (β = 1 ∧ δ = 0) := by omega
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl win
    · exact Or.inr win
  obtain ⟨A, B, v⟩ := joint_channels hn' hm hu hv hw pair
  let i := c22ActualSiteAtCRT δ (z + l*(-2))
  have hi : i ∈ rotated V z := mem_keys.mp win.added
  have hnew : i ∉ V := fun t => win.absent (mem_keys.mpr t)
  have hg : ChannelsAt q (keys U 0) (keys U 1)
      (keys (insert i V) 0) (keys (insert i V) 1) A B :=
    ⟨v.left, v.right, fun _ ht => v.plus _ (insert_keys hi 0 ht),
      fun _ ht => v.minus _ (insert_keys hi 1 ht), v.nontrivial⟩
  have hloss : 0 < loss q (sites (U,insert i V)) := positive_of_channels hg
  exact ⟨hnew, (insert_deleted q U V hp i hnew hloss).2⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixPower
