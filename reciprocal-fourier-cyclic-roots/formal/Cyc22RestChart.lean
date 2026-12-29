module

import Cyc22DigitsLabelCentralFlatPlace
public import Cyc22RestInjective

/-! The literal ordered field is equivalent to recovering the four affine coordinates. -/

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.CentralFold
  renaming keys_ext → shore_ext

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Seed

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

/-- Image of all seed parameters in the mask space. -/
@[expose] noncomputable def chart : Finset Masks := Finset.univ.image encode

theorem chart_size : chart.card = 24200 := by
  rw [chart, Finset.card_image_of_injective _ encode_inj, Finset.card_univ, parameter_count]

theorem chart_subset (q : C22ProjectiveRoot) : chart ⊆ remainder q := by
  intro p hp
  obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hp
  exact member q s

theorem lower_bound (q : C22ProjectiveRoot) :
    24200 ≤ ((repeated q).filter fun p => ¬ doubles p.2 = 1).card := by
  rw [← chart_size]
  exact Finset.card_le_card (chart_subset q)

/-- Representation by translated and scaled seed masks allowing a row parity swap. -/
@[expose] def Recognized (p : Masks) : Prop :=
  ∃ y m k l : F, m ≠ 0 ∧ l ≠ 0 ∧
    ((keys p.1 0 = copy y m more ∧ keys p.1 1 = copy y m less) ∨
     (keys p.1 1 = copy y m more ∧ keys p.1 0 = copy y m less)) ∧
    keys p.2 0 = copy k l plus ∧ keys p.2 1 = copy k (-l) plus

theorem recognized_iff (p : Masks) : Recognized p ↔ p ∈ chart := by
  constructor
  · rintro ⟨y, m, k, l, hm, hl, hr, hc, hd⟩
    have hv : colSet k l = p.2 :=
      shore_ext ((make_zero _ _).trans hc.symm) ((make_one _ _).trans hd.symm)
    apply Finset.mem_image.mpr
    rcases hr with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · have hu : rowSet false y m = p.1 :=
        shore_ext ((make_zero _ _).trans hx.symm) ((make_one _ _).trans hy.symm)
      exact ⟨(false, y, Units.mk0 m hm, k, Units.mk0 l hl), Finset.mem_univ _, Prod.ext hu hv⟩
    · have hu : rowSet true y m = p.1 :=
        shore_ext ((make_zero _ _).trans hy.symm) ((make_one _ _).trans hx.symm)
      exact ⟨(true, y, Units.mk0 m hm, k, Units.mk0 l hl), Finset.mem_univ _, Prod.ext hu hv⟩
  · intro hp
    obtain ⟨⟨b, y, m, k, l⟩, _, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨y, m, k, l, Units.ne_zero m, Units.ne_zero l, row_order b y m,
      make_zero _ _, make_one _ _⟩

/-- Requirement that every balanced actual pair have a seed representation. -/
@[expose] def Coverage (q : C22ProjectiveRoot) : Prop :=
  ∀ {p : Masks}, Actual q p → Balanced p → Recognized p

theorem literal_iff (q : C22ProjectiveRoot) :
    ((repeated q).filter fun p => ¬ doubles p.2 = 1).card = 24200 ↔ Coverage q := by
  change (remainder q).card = 24200 ↔ Coverage q
  constructor
  · intro hc p h _
    have eq : chart = remainder q := Finset.eq_of_subset_of_card_le (chart_subset q)
      (by rw [hc, chart_size])
    rw [recognized_iff, eq]
    apply back h.sizeU h.sizeV h.fits h.maj
    · rw [← key_inter]; exact h.common
    · rw [loss_sites q p]
      have hr := h.defect
      omega
  · intro h
    have hs : remainder q ⊆ chart := by
      intro p hp
      exact (recognized_iff p).mp (h (actual hp) (only_fives hp))
    apply le_antisymm
    · exact (Finset.card_le_card hs).trans_eq chart_size
    · exact lower_bound q

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Seed
