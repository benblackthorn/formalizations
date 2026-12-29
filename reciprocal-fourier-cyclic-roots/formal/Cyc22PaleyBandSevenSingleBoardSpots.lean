module

public import Cyc22PaleyBandSevenSingleBoardBook
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.BooleanAlgebra

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace Single

open SevenField

namespace Factor

namespace Board

/-- Underlying set of the seven board positions. -/
@[expose] def points {R : Type} [DecidableEq R] (p : Cells R) : Finset R :=
  {p.a,p.b,p.c,p.d,p.e,p.f,p.g}

theorem points_slide {R S : Type} [DecidableEq R] [DecidableEq S]
    (p : Cells R) (f : R → S) :
    points (slide p f) = (points p).image f := by
  simp only [points,slide,Finset.image_insert,Finset.image_singleton]

theorem position_ok (t : Parity.Kind) {n : ℕ} (h : n ∈ points (positions t)) :
    n < 11 ∧ ¬ Blank t n := by
  cases t <;> simp only [positions,points,Finset.mem_insert,Finset.mem_singleton,
    Blank,Parity.Kind.u,Parity.Kind.v] at h ⊢ <;> omega

theorem position_count (t : Parity.Kind) : (points (positions t)).card = 7 := by
  cases t <;> decide

theorem slot_cancel {t : Parity.Kind} {i j : ℕ} (hi : i < 11) (hj : j < 11)
    (h : halfSlot t i = halfSlot t j) : i = j := by
  have he : (i : F) = (j : F) := add_left_cancel h
  exact (digit_val hi).symm.trans ((congrArg ZMod.val he).trans (digit_val hj))

/-- Board positions shifted by the origin of the chosen frame. -/
@[expose] def spots (t : Parity.Kind) := slide (positions t) (halfSlot t)

theorem spot_count (t : Parity.Kind) : (points (spots t)).card = 7 := by
  rw [spots,points_slide,Finset.card_image_iff.mpr,position_count]
  exact fun _ hi _ hj => slot_cancel (position_ok t hi).1 (position_ok t hj).1

theorem spot_partition (t : Parity.Kind) :
    points (spots t) = (panel t).pointsᶜ := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro x hx
    rw [spots,points_slide] at hx
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hx
    apply Finset.mem_compl.mpr
    intro he
    obtain ⟨m,hm,he⟩ := (blank_iff t _).mp he
    obtain ⟨hl,hb⟩ := position_ok t hn
    have he' := slot_cancel (blank_read t 0 hm).1 hl he
    exact hb (he' ▸ hm)
  · rw [spot_count,key_compl,(panel t).card]

theorem on_position {t : Parity.Kind} {n : ℕ} (h : n ∈ points (positions t)) :
    letter t (halfSlot t n) = tape t n := letter_slot t (position_ok t h).1

end Board

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
