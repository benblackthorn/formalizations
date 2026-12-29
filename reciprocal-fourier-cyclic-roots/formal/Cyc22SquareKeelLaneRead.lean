module

public import Cyc22SquareKeelRawLanes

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

theorem translate_mass (hf : Wave f) (a b : Key) (c : Coeff) :
    mass (translatePair a b c) f=chord f a b*mass c f := by
  rw [translatePair,mass_sub,mass_rotate hf,mass_rotate hf,chord,sub_mul]

theorem chord_mass (hf : Wave f) (N : Finset Key) (R : Harbor.Trine) (t : Key) :
    mass (chordRaw N R t) f=chordColumn f N R t := by
  simp only [chordRaw,mass_plus,translate_mass hf,burst_mass hf,chordColumn,line3]

theorem rawA_mass (hf : Wave f) (D : Dock) (R : Harbor.Trine) (t : Key) :
    mass (rawA D R t) f=laneA f D R t := by
  cases e : D.tail <;> simp only [rawA,laneA,e,burst_mass hf,mass_sub,mass_pulse]

theorem rawB_mass (hf : Wave f) (D : Dock) (R : Harbor.Trine) (t : Key) :
    mass (rawB D R t) f=laneB f D R t := by
  cases e : D.tail <;> simp only [rawB,laneB,e,burst_mass hf,mass_sub,mass_pulse]

theorem rawC_mass (hf : Wave f) (D : Dock) (R : Harbor.Trine) (t : Key) :
    mass (rawC D R t) f=laneC f D R t := by
  cases e : D.tail <;> simp only [rawC,laneC,e,burst_mass hf,chord_mass hf,mass_pulse]
end

end Basin

end Keel

end Regular

end Grading

end Cyc22.Rect
