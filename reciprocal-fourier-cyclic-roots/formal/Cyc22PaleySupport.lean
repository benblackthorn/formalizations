module

public import Cyc22PaleySynthesis
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.BooleanAlgebra

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

/-- Complement of a reflected colour class. -/
@[expose] def majorKeys (y : F) (b : Bool) : Keys :=
  (reflectKeys y (colour b))ᶜ

theorem major_size (y : F) (b : Bool) : (majorKeys y b).card = 6 := by
  rw [majorKeys,key_compl,reflect_card,colour_card]

theorem major_mem {y x : F} {b : Bool} : x ∈ majorKeys y b ↔ y-x ∉ colour b := by
  rw [majorKeys,Finset.mem_compl,reflectKeys]
  apply not_congr
  constructor
  · intro hi
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hi
    rwa [sub_sub_cancel]
  · intro hi
    exact Finset.mem_image.mpr ⟨y-x,hi,sub_sub_cancel _ _⟩

/-- Difference of the wave sums of the two colour classes in the chosen order. -/
@[expose] def colourValue (q : C22ProjectiveRoot) (c b : Bool) : ℂ :=
  (∑ i ∈ colour (c != b), capWave q i) - ∑ i ∈ colour ((!c) != b), capWave q i

/-- Inverse transform of a word defined by shifted colour classes and a hole. -/
@[expose] def paleyWord (q : C22ProjectiveRoot) (h y : F) (c b : Bool) : Signal :=
  inverseWord q (holeWord q (unshift h (colour c)) (unshift h (colour (!c))) h y
    (colourValue q c b))

theorem spectrum_eq_iff (q : C22ProjectiveRoot) (c b : Bool) (t : F) :
    spectrum (c22ActualCRTPrimeRoot q) (colour c) (colour (!c)) t =
      colourValue q c b ↔ t ∈ colour b := by
  constructor
  · intro e
    have hp : 0 < (colour b).card := by rw [colour_card]; decide
    obtain ⟨v,hv⟩ := Finset.card_pos.mp hp
    have hs : BalancedSigns (colour c) (colour (!c)) :=
      ⟨colour_card _,colour_card _,colour_apart c,colour_nz c⟩
    exact colour_test b v hv t (sign_fibre (c22ActualCRTPrimeRoot_isPrimitiveRoot q) hs
      ((spectrum_colour (c22ActualCRTPrimeRoot q) c b hv).trans e.symm))
  · exact fun ht => spectrum_colour (c22ActualCRTPrimeRoot q) c b ht

/-- The synthesized relation has all six indicated majority coefficients
nonzero and exactly the other five zero, not merely a support bound. -/
theorem paley_support (q : C22ProjectiveRoot) (h y : F) (c b : Bool) (x : F) :
    paleyWord q h y c b x ≠ 0 ↔ x ∈ majorKeys y b := by
  have he := inverse_read q (colour_hole h c) y x (colourValue q c b)
  rw [recentre_unshift,recentre_unshift] at he
  have hn : (11 : ℂ) ≠ 0 := by norm_num
  have hu := congrArg (fun z : ℂ => z = 0) he
  simp only [mul_eq_zero,capWave_ne,hn,or_false,false_or,sub_eq_zero] at hu
  rw [major_mem,← spectrum_eq_iff q c b,paleyWord,ne_eq,hu,eq_comm]

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
