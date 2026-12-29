module

public import Cyc22DigitsLabelCentralFlatJetActualFull
import Mathlib.Data.Finset.Powerset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Three-element subsets of a prescribed set of sites. -/
abbrev triplesIn (A : Keys) : Finset Keys := A.powersetCard 3
/-- All unordered triples of field residues. -/
abbrev trays := triplesIn Finset.univ

theorem trays_mem {Y : Keys} : Y ∈ trays ↔ Y.card = 3 := by
  rw [trays,triplesIn,Finset.mem_powersetCard]
  exact and_iff_right (Finset.subset_univ _)

/-- Choice of the straight or alternative label triple. -/
@[expose] def frame : Bool → Labels
  | true => ![0,1,2]
  | false => ![0,1,3]

/-- Admissible slopes from the positive color class or all nonzero residues. -/
@[expose] def tilts (e : Bool) : Keys :=
  if e then colour true else Finset.univ.erase 0

theorem frame_clean (e : Bool) : Clean (frame e) := by cases e <;> decide
theorem frame_split (e : Bool) : cub (frame e) = 0 ↔ e = true := by cases e <;> decide
theorem frame_square (e : Bool) : sqr (frame e) ≠ 0 := by cases e <;> decide

theorem tilt_size (e : Bool) : (tilts e).card = if e then 5 else 10 := by
  cases e
  · rw [tilts,ite_eq_right (by decide : false ≠ true),
      Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,ZMod.card]; decide
  · exact colour_size true

variable {a b h k : F} {e d : Bool}

theorem tilt_ne (ha : a ∈ tilts e) : a ≠ 0 := by
  cases e
  · exact (Finset.mem_erase.mp ha).1
  · exact colour_ne (d := true) ha

theorem move_clean (h : F) (ha : a ≠ 0) {y : Labels} (hy : Clean y) :
    Clean (changeThree h a y) := by
  have hi := change_inj h ha
  exact ⟨fun he => hy.1 (hi he),fun he => hy.2.1 (hi he),fun he => hy.2.2 (hi he)⟩

theorem frame_stats {x y : Labels} (hx : Clean x) (hy : Clean y)
    (hxy : Sites x = Sites y) : mean x = mean y ∧ sqr x = sqr y ∧ cub x = cub y := by
  have he (f : F → F) :
      f (x 0)+f (x 1)+f (x 2) = f (y 0)+f (y 1)+f (y 2) := by
    rw [add_assoc,← three_sum hx,hxy,three_sum hy,add_assoc]
  have h₀ : mean x = mean y := congrArg (fun t : F => 4*t) (he id)
  refine ⟨h₀,?_,?_⟩
  · simp only [sqr,pw,centred,h₀]
    exact he (fun z => (z-mean y)^2)
  · simp only [cub,pw,centred,h₀]
    exact he (fun z => (z-mean y)^3)

theorem frame_test (h : F) (ha : a ≠ 0) (e : Bool) :
    cub (changeThree h a (frame e)) = 0 ↔ e = true := by
  rw [change_cube,mul_eq_zero,or_iff_right (pow_ne_zero 3 ha),frame_split]

theorem recover_tilt (ha : a ∈ tilts e) (hb : b ∈ tilts e)
    (h₂ : a^2 = b^2) (h₃ : a^3*cub (frame e) = b^3*cub (frame e)) : a = b := by
  by_cases he : e = true
  · subst e
    have hs : a^5 = b^5 :=
      ((colour_mem (d := true) (x := a)).mp ha).trans
        ((colour_mem (d := true) (x := b)).mp hb).symm
    apply mul_right_cancel₀ (pow_ne_zero 2 (pow_ne_zero 2 (tilt_ne ha)))
    calc
      _ = a^5 := by ring
      _ = b^5 := hs
      _ = _ := by rw [h₂]; ring
  · have hn : cub (frame e) ≠ 0 := mt (frame_split e).mp he
    apply mul_right_cancel₀ (pow_ne_zero 2 (tilt_ne ha))
    calc
      _ = a^3 := by ring
      _ = b^3 := mul_right_cancel₀ hn h₃
      _ = _ := by rw [h₂]; ring

theorem frame_inj (ha : a ∈ tilts e) (hb : b ∈ tilts d)
    (hS : Sites (changeThree h a (frame e)) = Sites (changeThree k b (frame d))) :
    e = d ∧ h = k ∧ a = b := by
  obtain ⟨hm,hs,hc⟩ := frame_stats (move_clean h (tilt_ne ha) (frame_clean e))
    (move_clean k (tilt_ne hb) (frame_clean d)) hS
  have ht : e = d := by
    have he := (frame_test h (tilt_ne ha) e).symm
    rw [hc,frame_test k (tilt_ne hb)] at he
    cases e <;> cases d <;> revert he <;> decide
  subst d
  rw [change_square,change_square] at hs
  rw [change_cube,change_cube] at hc
  have hab := recover_tilt ha hb (mul_right_cancel₀ (frame_square e) hs) hc
  rw [change_mean,change_mean,hab] at hm
  exact ⟨rfl,add_right_cancel hm,hab⟩

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
