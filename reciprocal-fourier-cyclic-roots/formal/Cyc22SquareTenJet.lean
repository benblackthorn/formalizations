module

public import Cyc22SquareTenReduction

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSix.Upper
  renaming Jet → Reduced

open Legendre.Kary.Signed.C22PrimeNewton renaming F → Z

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Regular

open Cyc22.LengthInterface

namespace Singleton

open Lag.Five

namespace Decade
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Sound (wave)
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Short
  (wave_order wave_pow)
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Jet
  (series E1 E2 E3 E4 series_pow integral_divisor phi B)
open Polynomial
namespace Residue

/-- Four contiguous digits. Their residues do not stand for a complex value. -/
@[expose] def Pack (q : ℂ) (w : Frame.MapKey) (x : ℂ) (a b c d : Z) : Prop :=
  ∃ z : Reduced, Linked q w x (C a + X*(C b + X*(C c + X*(C d + X*z))))

variable {q : ℂ} {w : Frame.MapKey} {a b c d e f g h : Z} {x y : ℂ}

theorem Pack.edit (p : Pack q w x a b c d) (ea : a=e) (eb : b=f)
    (ec : c=g) (ed : d=h) : Pack q w x e f g h := by
  rw [←ea,←eb,←ec,←ed]
  exact p

theorem Pack.sub (p : Pack q w x a b c d) (r : Pack q w y e f g h) :
    Pack q w (x-y) (a-e) (b-f) (c-g) (d-h) := by
  obtain ⟨u,t,i,j⟩ := p
  obtain ⟨v,z,k,l⟩ := r
  refine ⟨u-v,t-z,by rw [map_sub,i,k],?_⟩
  rw [map_sub,j,l]
  simp only [map_sub]
  ring

theorem Pack.scale (p : Pack q w x a b c d) (m : ℤ) :
    Pack q w ((m:ℂ)*x) ((m:Z)*a) ((m:Z)*b) ((m:Z)*c) ((m:Z)*d) := by
  obtain ⟨u,t,i,j⟩ := p
  refine ⟨(m:Reduced)*u,(m:Integral)*t,by rw [map_mul,map_intCast,i],?_⟩
  rw [map_mul,map_intCast,j]
  simp only [map_mul,map_intCast]
  ring

theorem Pack.at0 (p : Pack q w x a b c d) : Lead q w x 0 a := by
  obtain ⟨u,t,i,j⟩ := p
  exact ⟨C b+X*(C c+X*(C d+X*u)),t,i,by rw [pow_zero,one_mul]; exact j⟩

theorem Pack.at1 (p : Pack q w x 0 b c d) : Lead q w x 1 b := by
  obtain ⟨u,t,i,j⟩ := p
  refine ⟨C c+X*(C d+X*u),t,i,?_⟩
  rw [j,map_zero,zero_add,pow_one]

theorem Pack.at2 (p : Pack q w x 0 0 c d) : Lead q w x 2 c := by
  obtain ⟨u,t,i,j⟩ := p
  refine ⟨C d+X*u,t,i,?_⟩
  rw [j,map_zero,zero_add]
  ring

theorem Pack.at3 (p : Pack q w x 0 0 0 d) : Lead q w x 3 d := by
  obtain ⟨u,t,i,j⟩ := p
  refine ⟨u,t,i,?_⟩
  rw [j,map_zero,zero_add]
  ring

theorem packet (hq : IsPrimitiveRoot q 22) (w : Frame.MapKey) (a : Z) :
    Pack q w (wave q w a) 1 (30*a) (450*a^2) (4500*a^3) := by
  have cast : (a.val : Z) = a := (by decide : ∀ x : Z, (x.val : Z) = x) a
  have eq : (a.val : Reduced) = C a := by
    exact (map_natCast (C : Z →+* Reduced) a.val).symm.trans (congrArg C cast)
  obtain ⟨k,hk⟩ := series_pow (X : Reduced) a.val
  refine ⟨E4 X (C a)+X^3*k,(X:Integral)^a.val,?_,?_⟩
  · rw [aeval_X_pow,wave_pow hq,cast]
  · rw [map_pow,routeX,hk,eq]
    simp only [series,E1,E2,E3,map_one,map_mul,map_pow,map_ofNat]
    ring

end Residue

end Decade

end Singleton

end Regular

end Grading

end Cyc22.Rect
