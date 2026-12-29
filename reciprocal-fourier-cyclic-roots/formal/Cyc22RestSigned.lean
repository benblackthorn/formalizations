module

import Cyc22SixPowerOrient
public import Cyc22RestSupport
public import Cyc22PaleyDependence

/-! The complex dependence at the original q and either actual row parity. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Seed

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

theorem signed (q : C22ProjectiveRoot) (y k : F) {m l : F}
    (hm : m ≠ 0) (hl : l ≠ 0) :
    ∃ A B : Signal, ChannelsAt q (copy y m more) (copy y m less)
      (copy k l plus) (copy k (-l) plus) A B := by
  let u := m*l
  let S := packet q y m k u
  let T := packet q y m k (-u)
  let A : Signal := fun x => (S x + T x)/2
  let B : Signal := fun x => (S x - T x)/2
  have hp : A+B = S := by
    funext x
    rw [Pi.add_apply]
    unfold A B
    ring
  have hn : A-B = T := by
    funext x
    rw [Pi.sub_apply]
    unfold A B
    ring
  refine ⟨A, B, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    by_contra ho
    have hs : S x = 0 := by
      by_contra hz
      exact ho (packet_within q y m k u x hz)
    have ht : T x = 0 := by
      by_contra hz
      exact ho (packet_within q y m k (-u) x hz)
    apply hx
    unfold A
    rw [hs, ht, zero_add, zero_div]
  · intro x hx
    by_contra ho
    have he : S x = T x := packet_agree q y m k (mul_ne_zero hm hl) ho
    apply hx
    unfold B
    rw [he, sub_self, zero_div]
  · rw [hp]
    intro s hs
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hs
    exact packet_zero q y k (show l*r*m = u*r by unfold u; ring) hr
  · rw [hn]
    intro s hs
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hs
    exact packet_zero q y k (show -l*r*m = (-u)*r by unfold u; ring) hr
  · rintro ⟨ha, hb⟩
    have hs : S = 0 := by rw [← hp, ha, hb, zero_add]
    exact packet_live q y k u hm hs

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixPower
  renaming exchange_rows → row_swap

theorem original_loss (q : C22ProjectiveRoot) {U V : Shore} {y m k l : F}
    (hm : m ≠ 0) (hl : l ≠ 0)
    (rows : (keys U 0 = copy y m more ∧ keys U 1 = copy y m less) ∨
      (keys U 1 = copy y m more ∧ keys U 0 = copy y m less))
    (hc : keys V 0 = copy k l plus) (hd : keys V 1 = copy k (-l) plus) :
    0 < loss q (sites (U,V)) := by
  obtain ⟨A, B, w⟩ := signed q y k hm hl
  rw [← hc, ← hd] at w
  rcases rows with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rw [← hx, ← hy] at w
    exact positive_of_channels w
  · rw [← hx, ← hy] at w
    exact positive_of_channels (row_swap w)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Seed
