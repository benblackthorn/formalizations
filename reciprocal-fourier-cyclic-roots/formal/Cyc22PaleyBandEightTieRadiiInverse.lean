module

public import Cyc22PaleyBandEightTieRadii
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenFour

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField SevenSix SevenFive

variable {K H N : Keys} {I J : Radii} {i j : Fin 5}

theorem read_spread (h : EvenKeys K) (hz : 0 ∉ K) (hc : K.card = 4) :
    ∃ R : Radii, R.card = 2 ∧ K = spread R := by
  let R : Radii := Finset.univ.filter fun i => fourRay i ∈ K
  have hr (k : Fin 5) : k ∈ R ↔ fourRay k ∈ K := by simp [R]
  have he : K = spread R := by
    ext x
    constructor
    · intro hx
      obtain ⟨k,ha|ha⟩ := ray (show x ≠ 0 from fun e => hz (e ▸ hx))
      · exact spread_mem.mpr ⟨k,(hr k).mpr (ha ▸ hx),.inl ha⟩
      · have hm := h x hx
        rw [ha,neg_neg] at hm
        exact spread_mem.mpr ⟨k,(hr k).mpr hm,.inr ha⟩
    · intro hx
      obtain ⟨k,hk,rfl|rfl⟩ := spread_mem.mp hx
      · exact (hr k).mp hk
      · exact h _ ((hr k).mp hk)
  rw [he,spread_card] at hc
  exact ⟨R,by omega,he⟩

/-- Triple of zero and opposite representatives on one axis. -/
@[expose] def axial (i : Fin 5) := holes (fourRay i) (-fourRay i)

theorem axial_size (i : Fin 5) : (axial i).card = 3 :=
  (opposite_self (four_ray_ne i)).hole_size

theorem axial_mem {x : F} : x ∈ axial i ↔ x=0 ∨ x=fourRay i ∨ x= -fourRay i := by
  simp only [axial,holes,Finset.mem_insert,Finset.mem_singleton]

theorem axial_inj (h : axial i = axial j) : i = j := by
  have hi : fourRay i ∈ axial j := by rw [← h,axial_mem]; exact .inr (.inl rfl)
  rcases axial_mem.mp hi with he|he|he
  · exact (four_ray_ne i he).elim
  · exact four_ray_inj i j he
  · exact (four_ray_avoid i j he).elim

theorem read_axial (h : EvenKeys H) (hz : 0 ∈ H) (hc : H.card = 3) :
    ∃ i, H = axial i := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (H.erase 0).card by
    rw [Finset.card_erase_of_mem hz,hc]; decide)
  obtain ⟨hn,ht⟩ := Finset.mem_erase.mp hx
  obtain ⟨k,he⟩ := ray hn
  have ha : fourRay k ∈ H := by
    rcases he with he|he
    · exact he ▸ ht
    · have hm := h _ ht
      rwa [he,neg_neg] at hm
  refine ⟨k,(Finset.eq_of_subset_of_card_le ?_ (by rw [hc,axial_size])).symm⟩
  intro y hy
  rcases axial_mem.mp hy with rfl|rfl|rfl
  · exact hz
  · exact ha
  · exact h _ ha

end SevenFour

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
