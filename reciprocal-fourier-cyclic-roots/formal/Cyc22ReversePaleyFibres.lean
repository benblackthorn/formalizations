module

public import Cyc22ReversePaleyStencil

/-! Midpoint and sign fibres on the literal column coordinates. -/

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane
  renaming tone_plus → tone_pos

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane
  renaming tone_minus → tone_neg

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Paley

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Mirror

attribute [local instance] primeFact

theorem split_pair {x y : F} (h : x ≠ y) :
    ∃ m r : F, r ≠ 0 ∧ x = m+r ∧ y = m-r := by
  have he : (2:F)*6 = 1 := by decide
  refine ⟨6*(x+y),6*(x-y),mul_ne_zero (by decide) (sub_ne_zero.mpr h),?_,?_⟩
  · linear_combination -x*he
  linear_combination -y*he

theorem stencil_card (m : F) {h : F} (hh : h ≠ 0) : (stencil m h).card = 4 := by
  let T : Keys := {2,-2,4,-4}
  have hi : Function.Injective (fun x : F => m+h*x) := (chart_bijective m hh).injective
  have he : stencil m h = T.image (fun x : F => m+h*x) := by
    simp only [stencil,T,Finset.image_insert,Finset.image_singleton,mul_neg,
      ← sub_eq_add_neg]
    rw [mul_comm h 2,mul_comm h 4]
  rw [he,Finset.card_image_of_injective _ hi]
  decide

/-- Residues with the given signed digit at one shift. -/
abbrev fibre (a : F) (n : ℤ) : Keys :=
  (Finset.univ : Keys).filter fun e => word e a = n

theorem mem_fibre {a e : F} {n : ℤ} : e ∈ fibre a n ↔ word e a = n := by
  simp [fibre]

theorem fibre_plus (a : F) : fibre a 1 = P.image (fun x => a+x) := by
  ext e
  rw [mem_fibre]
  constructor
  · intro h
    refine Finset.mem_image.mpr ⟨e-a,(in_P _).mpr ?_,by ring⟩
    rw [← tone_cast,show tone (e-a) = 1 from h,Int.cast_one]
  intro h
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
  rw [word,add_sub_cancel_left]
  exact tone_pos ((in_P x).mp hx)

theorem fibre_minus (a : F) : fibre a (-1) = N.image (fun x => a+x) := by
  ext e
  rw [mem_fibre]
  constructor
  · intro h
    refine Finset.mem_image.mpr ⟨e-a,(in_N _).mpr ?_,by ring⟩
    rw [← tone_cast,show tone (e-a) = -1 from h,Int.cast_neg,Int.cast_one]
  intro h
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
  rw [word,add_sub_cancel_left]
  exact tone_neg ((in_N x).mp hx)

theorem fibre_card (a : F) {n : ℤ} (hn : n = 1 ∨ n = -1) :
    (fibre a n).card = 5 := by
  have hi : Function.Injective (fun x : F => a+x) := fun _ _ h => add_left_cancel h
  rcases hn with rfl | rfl
  · rw [fibre_plus,Finset.card_image_of_injective _ hi,counts.1]
  rw [fibre_minus,Finset.card_image_of_injective _ hi,counts.2]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Paley
