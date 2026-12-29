module

public import Cyc22DigitsLabelCentralFlatQuadBarePrint

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (sign scale gauss_eval)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Unwind

variable {q : C22ProjectiveRoot} {a b : CoeffRow} {n i : ℕ}

variable {x w a₀ d : F} {p : Masks} {b₀ c₀ : Bool} {y t : Quartet} {N : Keys}

theorem anchor_inj {w d s r : F}
    (ha : changeKey w d (-1) = changeKey s r (-1))
    (hb : changeKey w d 1 = changeKey s r 1) : w = s ∧ d = r := by
  have hh : d = r := by
    apply mul_left_cancel₀ (by decide : (2 : F) ≠ 0)
    calc
      _ = changeKey w d 1 - changeKey w d (-1) := by unfold changeKey; ring
      _ = _ := by rw [ha,hb]; unfold changeKey; ring
  subst r
  unfold changeKey at hb
  exact ⟨add_right_cancel hb,rfl⟩

theorem bare_unique : Set.InjOn barePrint ↑bareForms := by
  rintro ⟨z,⟨x,a⟩,b,c,w,d⟩ hp ⟨Z,⟨X,A⟩,B,C,W,D⟩ hP he
  have ha : a ∈ slopes (shapeIndex 0) := (bare_input.mp hp).1
  have hA : A ∈ slopes (shapeIndex 0) := (bare_input.mp hP).1
  have hd : d ≠ 0 := (bare_input.mp hp).2
  have hD : D ≠ 0 := (bare_input.mp hP).2
  have hy := four_sites (shift_clean x (slope_unit ha) (cloud_clean 0))
  have hY := four_sites (shift_clean X (slope_unit hA) (cloud_clean 0))
  have ht := four_sites (shift_clean x (slope_unit ha) wide_clean)
  have hT := four_sites (shift_clean X (slope_unit hA) wide_clean)
  obtain ⟨hc,hu,hv,hN⟩ := marked_inj (b := c) (c := C)
    (band_data w hd (flag_clean z)).1 (band_data W hD (flag_clean Z)).1
    (congrArg Prod.snd he)
  obtain ⟨hw,hh⟩ := anchor_inj hu hv
  subst W D
  have hz := flag_inj (Finset.image_injective (change_inj w hd) hN)
  obtain ⟨hb,_,hy'⟩ := place_unique (d := b) (e := B)
    (strict_four hy ht) (strict_four hY hT) (congrArg Prod.fst he)
  rw [shift_sites,shift_sites,cloud_tag] at hy'
  obtain ⟨hx,_,ha'⟩ := recover_plain ha hA hy'
  subst Z X A B C
  rfl

theorem front_size : flagFront.card = 48400 :=
  (Finset.card_image_of_injOn bare_unique).trans bare_size

theorem back_size : flagBack.card = 48400 := by
  have hi : Function.Injective other :=
    fun _ _ he => by simpa only [other_twice] using congrArg other he
  exact (Finset.card_image_of_injective flagFront hi).trans front_size

end Unwind

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
