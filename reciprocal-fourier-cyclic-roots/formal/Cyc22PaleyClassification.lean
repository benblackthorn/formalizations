module

public import Cyc22PaleyCodes
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Prod

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

private theorem shape_seven {q : C22ProjectiveRoot} {U V : Shore}
    (hp : (U,V) ∈ positiveSites q 7 10) :
    majority U = 6 ∧ (∃ h, OneHole (keys V 0) (keys V 1) h) ∧
      (c22OrderedFourierMinor q U V).rank < U.card := by
  obtain ⟨hs,hf,hl⟩ := Finset.mem_filter.mp hp
  obtain ⟨hu,hv⟩ := mem_shape.mp hs
  change U.card = 7 at hu
  change V.card = 10 at hv
  obtain ⟨ha,hb,_⟩ := split_numbers U
  obtain ⟨hd,he,_⟩ := split_numbers V
  obtain ⟨ht,h₁,h₂⟩ := positive_bounds (U := U) (V := V) (q := q) (by omega) hf hl
  rw [loss_sites] at hl
  dsimp only at hl
  have hk : (c22OrderedFourierMinor q U V).rank < U.card := by omega
  have hm : majority U = 6 := by omega
  exact ⟨hm,one_hole (by omega) (by omega) (by omega),hk⟩

/-- No orientation is quotiented out. Membership returns parameters
for these exact physical rows and columns, in that order. -/
theorem positive_has_codes {q : C22ProjectiveRoot} {U V : Shore}
    (hp : (U,V) ∈ positiveSites q 7 10) :
    ∃ r v, rowCode r = U ∧ colCode v = V := by
  obtain ⟨ha,⟨h,a⟩,hk⟩ := shape_seven hp
  have hu : U.card = 7 := (mem_shape.mp (Finset.mem_filter.mp hp).1).1
  have ht := key_total U
  have hm := key_majority U
  obtain ⟨A,B,w⟩ := physical_channels hk
  by_cases h₀ : (keys U 0).card = 6
  · obtain ⟨y,hy⟩ := Finset.card_eq_one.mp
      (show (keys U 1).card = 1 by omega)
    rw [hy] at w
    obtain ⟨b,c,hx,he,ho⟩ := channels_six q a y h₀ ⟨A,B,w⟩
    refine ⟨(y,b,false),(h,c),?_,?_⟩
    · change pack (majorKeys y b) {y} = U
      rw [← hx,← hy,pack_keys]
    · change pack (unshift h (colour c)) (unshift h (colour (!c))) = V
      rw [← he,← ho,pack_keys]
  · have h₁ : (keys U 1).card = 6 := by omega
    obtain ⟨y,hy⟩ := Finset.card_eq_one.mp
      (show (keys U 0).card = 1 by omega)
    rw [hy] at w
    obtain ⟨b,c,hx,he,ho⟩ := channels_six q a y h₁ ⟨B,A,w.swap⟩
    refine ⟨(y,b,true),(h,c),?_,?_⟩
    · change pack {y} (majorKeys y b) = U
      rw [← hx,← hy,pack_keys]
    · change pack (unshift h (colour c)) (unshift h (colour (!c))) = V
      rw [← he,← ho,pack_keys]

theorem seven_ten_sites (q : C22ProjectiveRoot) :
    positiveSites q 7 10 = (Finset.univ.image rowCode) ×ˢ (Finset.univ.image colCode) := by
  apply Finset.ext
  rintro ⟨U,V⟩
  rw [Finset.mem_product]
  constructor
  · intro hp
    obtain ⟨r,v,e,f⟩ := positive_has_codes hp
    exact ⟨Finset.mem_image.mpr ⟨r,Finset.mem_univ _,e⟩,
      Finset.mem_image.mpr ⟨v,Finset.mem_univ _,f⟩⟩
  · rintro ⟨hr,hv⟩
    obtain ⟨r,_,e⟩ := Finset.mem_image.mp hr
    obtain ⟨v,_,f⟩ := Finset.mem_image.mp hv
    change rowCode r = U at e
    change colCode v = V at f
    rw [← e,← f]
    exact codes_positive q r v

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
