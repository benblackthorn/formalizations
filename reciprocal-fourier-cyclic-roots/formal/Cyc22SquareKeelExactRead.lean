module

public import Cyc22SquareKeelLaneRead

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

namespace Regular

open Cyc22.LengthInterface

namespace Keel

open Cyc22.Eleven.Fixture.Transport

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Basin

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon
open Pair
open Hub.InColors.Gallery

section
variable {K : Type} [CommRing K] {f : Key → K}

theorem integral3_mass (hf : Wave f) (U V F : Key → Coeff) (a b c : Key) :
    mass (integral3 U V F a b c) f =
    leg (fun t => mass (U t) f) (fun t => mass (V t) f)
      (fun t => mass (F t) f) a b c := by
  simp only [integral3,twiceWheel,mass_plus,mass_sub,mass_product hf,leg,wheel]

theorem integral5_mass (hf : Wave f) (D : Dock) (R : Harbor.Trine) (Z : FiveSlots) :
    mass (integral5 D R Z) f=trueFive f D R Z := by
  simp only [integral5,integral3_mass hf,cycle_mass hf,rawA_mass hf,rawB_mass hf,
    rawC_mass hf,trueFive,signed5]

theorem any_image (hf : Wave f) (hp : (∑ i : Key,f i)=0)
    {q : ℂ} (hq : IsPrimitiveRoot q 22) {D : Dock} {R : Harbor.Trine} {Z : FiveSlots}
    (h : trueFive (W q) D R Z=0) : trueFive f D R Z=0 := by
  have e : Shared93.Jet.ev q (integral5 D R Z)=0 :=
    (integral5_mass (original_wave hq) D R Z).trans h
  have eq := Shared93.Jet.flat hq (integral5 D R Z) e
  rw [←integral5_mass hf,mass]
  calc
    _ = (∑ i : Key,f i) * ((integral5 D R Z (Fin.last 10) : ℤ) : K) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [eq i]
    _ = 0 := by rw [hp,zero_mul]
end

/-- Boolean check that every integer coefficient of the five-position test vanishes. -/
@[expose] def allBins (D : Dock) (R : Harbor.Trine) (Z : FiveSlots) : Bool :=
  decide (∀ i : Key,integral5 D R Z i=0)

theorem affirmative {q : ℂ} (hq : IsPrimitiveRoot q 22) {D : Dock}
    {R : Harbor.Trine} {Z : FiveSlots}
    (h : allBins D R Z=true) : trueFive (W q) D R Z=0 := by
  have c : ∀ i : Key,integral5 D R Z i=0 := of_decide_eq_true h
  rw [←integral5_mass (original_wave hq)]
  simp [mass,c]

end Basin

end Keel

end Regular

end Grading

end Cyc22.Rect
