module

public import Cyc22SquareKeelShift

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

namespace Pair

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon

theorem literal_mass {R : Type} [CommRing R] {f : Key → R} (hf : Wave f)
    (P : Profile) (Z : FourSet) :
    mass (literal P Z) f = evaluate f P Z := by
  simp only [literal,mass_sub,mass_product hf,cycle_mass hf,limb_mass hf,
    rest_mass hf,evaluate,test]

/-- No modular-zero inference. Zero integral coefficients suffice at
every actual primitive root, including after either independent scale. -/
theorem vanished {q : ℂ} (hq : IsPrimitiveRoot q 22) {P : Profile} {Z : FourSet}
    (hc : ∀ i : Key,literal P Z i=0) :
    evaluate (W q) P Z=0 := by
  rw [←literal_mass (original_wave hq)]
  simp [mass,hc]

theorem to_place {R : Type} [CommRing R] {f : Key → R}
    (hf : Wave f) (hp : (∑ i : Key,f i)=0)
    {q : ℂ} (hq : IsPrimitiveRoot q 22) {P : Profile} {Z : FourSet}
    (h : evaluate (W q) P Z=0) : evaluate f P Z=0 := by
  have c : Shared93.Jet.ev q (literal P Z)=0 := (literal_mass (original_wave hq) P Z).trans h
  have eq := Shared93.Jet.flat hq (literal P Z) c
  rw [← literal_mass hf,mass]
  calc
    _ = (∑ i : Key,f i) * ((literal P Z (Fin.last 10) : ℤ) : R) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [eq i]
    _ = 0 := by rw [hp,zero_mul]

end Pair

end Keel

end Regular

end Grading

end Cyc22.Rect
